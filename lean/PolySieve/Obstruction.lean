import PolySieve.Excess

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open Filter

variable {h l : ℕ} {Q δ : ℝ}

theorem length_cost (h l : ℕ) (hq : 1 ≤ Q) (hd : 0 < δ) :
    (Q*criticalN h l Q)^δ ≤ 2^δ * Q^((↑(h*l+l+1:ℕ):ℝ)*δ) := by
  have h0 := zero_lt_one.trans_le hq
  have ht : (criticalN h l Q:ℝ) ≤ 2*Q^(h*l+l) := round_up (one_le_pow₀ hq)
  rw [Real.rpow_natCast_mul h0.le,← Real.mul_rpow (by norm_num) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hd.le
  rw [pow_succ']
  exact (mul_le_mul_of_nonneg_left ht h0.le).trans_eq (by ring)

/-- No constant works, even allowing the indicated positive power of QN. -/
theorem hm_failure_power (hh : 2 ≤ h) (hl : 1 ≤ l) (hd : 0 < δ)
    (hg : (↑(h*l+l+1:ℕ):ℝ)*δ < gainExp h l) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ Q : ℝ in atTop,
      K*(Q*criticalN h l Q)^δ*benchmark h l Q < boxDelta h l Q (criticalN h l Q) := by
  let e := (↑(h*l+l+1:ℕ):ℝ)*δ
  let ε := (gainExp h l-e)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hg)
  have heq : gainExp h l-ε = ε+e := by unfold ε; ring
  obtain ⟨A,hA,ha⟩ := critical_excess (show 1 ≤ h by omega) hl he
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_rpow_atTop he).eventually_gt_atTop (K*2^δ/A)] with Q hq ht
  have h0 : 0 < Q := by linarith
  apply (lt_div_iff₀ (benchmark_pos h l hq)).mp
  apply lt_of_lt_of_le _ (ha Q hq)
  calc
    _ ≤ K*(2^δ*Q^e) := mul_le_mul_of_nonneg_left (length_cost h l (by linarith) hd) hK.le
    _ < A*Q^(gainExp h l-ε) := by
      rw [heq,Real.rpow_add h0,← mul_assoc,← mul_assoc]
      apply mul_lt_mul_of_pos_right _ (by positivity)
      rw [mul_comm A]
      exact (div_lt_iff₀ hA).mp ht

theorem hm_obstruction (hh : 2 ≤ h) (hl : 1 ≤ l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, 0 < K → ∀ᶠ Q : ℝ in atTop,
      K*(Q*criticalN h l Q)^δ*benchmark h l Q < boxDelta h l Q (criticalN h l Q) := by
  have he := gain_pos hh hl
  have hd : (0:ℝ) < (↑(h*l+l+1:ℕ):ℝ) := by positivity
  refine ⟨(gainExp h l/2)/(↑(h*l+l+1:ℕ):ℝ),by positivity,
    hm_failure_power hh hl (by positivity) ?_⟩
  rw [mul_div_cancel₀ _ hd.ne']
  linarith

end PolySieve

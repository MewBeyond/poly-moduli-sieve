import PolySieve.CriticalLength
import PolySieve.Progressions

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


def targetStep (k : ℕ) (D Q N : ℝ) : ℝ := (16*D*N/Q^k)^((k:ℝ)⁻¹)

variable {k : ℕ} {D F Q N d y Δ : ℝ}

theorem target_ge (hd : 1 ≤ D) (hq : 1 ≤ Q) (hn : Q^k ≤ N) :
    1 ≤ targetStep k D Q N := by
  have hp : 0 < Q := by linarith
  have h0 := (pow_pos hp k).trans_le hn
  apply Real.one_le_rpow _ (by positivity)
  exact (one_le_div (by positivity)).mpr
    (hn.trans (le_mul_of_one_le_left h0.le (by linarith)))

theorem target_bounds (hk : 1 ≤ k) (hd : 1 ≤ D) (hq : 0 < Q) (hn : 0 < N)
    (hf : 0 < F) (hl : targetStep k D Q N ≤ d) (hu : d ≤ F*targetStep k D Q N) :
    16*D*N ≤ d^k*Q^k ∧ extra k Q N*d ≤ (16*D*F)*Q := by
  have hD : 0 < D := by linarith
  have ht : 0 < targetStep k D Q N := by unfold targetStep; positivity
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < Q^k)).mp
    have h := pow_le_pow_left₀ ht.le hl k
    rwa [targetStep,Real.rpow_inv_natCast_pow (by positivity) (by omega)] at h
  have ht' : extra k Q N * targetStep k D Q N = (16*D)^((k:ℝ)⁻¹)*Q := by
    rw [extra,targetStep,one_div,Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hn.le,Real.pow_rpow_inv_natCast hq.le (by omega)]
    field_simp
  apply (mul_le_mul_of_nonneg_left hu (extra_nonneg _ _ hn.le)).trans
  rw [mul_left_comm,ht',← mul_assoc,mul_comm F]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (by linarith)
      (inv_le_one_of_one_le₀ (by exact_mod_cast hk))) hf.le) hq.le

theorem lower_from_steps (l : ℕ) (hd : 0 < d) (hd' : 0 ≤ D) (hy : 0 ≤ y)
    (hn : 0 ≤ N) (hs : N ≤ Δ) (he : y*d ≤ D*Q)
    (h : d ≤ Q/2 → ∃ u : ℝ, 0 ≤ u ∧ Q ≤ 4*d*u ∧ N*u^l/4 ≤ Δ) :
    N*(1+y^l) ≤ (1+4*(4*D)^l)*Δ := by
  have hu : ∃ u : ℝ, 0 ≤ u ∧ Q ≤ 4*d*u ∧ N*u^l/4 ≤ Δ := by
    by_cases hb : d ≤ Q/2
    · exact h hb
    · exact ⟨1,zero_le_one,by linarith,by rw [one_pow]; linarith⟩
  obtain ⟨u,h0,hq,hg⟩ := hu
  have h' : y ≤ 4*D*u := by
    apply (mul_le_mul_iff_left₀ hd).mp
    exact he.trans ((mul_le_mul_of_nonneg_left hq hd').trans_eq (by ring))
  rw [mul_add,mul_one,add_mul,one_mul]
  refine add_le_add hs ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h' l) hn).trans ?_)
  rw [mul_pow]
  exact (le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hg (show 0 ≤ 4*(4*D)^l by positivity))

theorem hit_scale {b : ℕ} {d : ℕ} (hd : 0 < D) (hb : Q^k ≤ D*b)
    (hl : 16*D*N ≤ (d:ℝ)^k*Q^k) :
    16*N ≤ (((d:ℤ)^k : ℤ) : ℝ)*b := by
  rw [Int.cast_pow,Int.cast_natCast]
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [show D*(16*N) = 16*D*N by ring]
  exact hl.trans ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (d:ℝ)^k)).trans_eq
    (by ring))

theorem extra_product {h l : ℕ} (hl : 1 ≤ l) (Q : ℝ) (hn : 0 < N) :
    extra h (Q^l) N = (extra (h*l) Q N)^l := by
  rw [extra,extra,div_pow,← Real.rpow_mul_natCast hn.le,← pow_mul,mul_comm l 2,pow_mul]
  congr 2
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  push_cast
  rw [← div_div,div_mul_cancel₀ _ hl'.ne']

end PolySieve

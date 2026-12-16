import PolySieve.Corollary

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open Filter Topology

theorem log_order {F : ℕ → ℝ} {e : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ᶠ q : ℕ in atTop, A*(q:ℝ)^e ≤ F q ∧ F q ≤ B*(q:ℝ)^(e+ε)) :
    Tendsto (fun q : ℕ => Real.log (F q)/Real.log q) atTop (𝓝 e) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε/2 := by positivity
  obtain ⟨A,B,hA,hB,hq⟩ := h (ε/2) he'
  have ht : Tendsto (fun q : ℕ => Real.log q) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hq,eventually_ge_atTop 2,ht.eventually_gt_atTop (-(Real.log A)/ε),
    ht.eventually_gt_atTop (Real.log B/(ε/2))] with q hu hq h1 h2
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have q0 := zero_lt_one.trans hq'
  have hA' : 0 < A*(q:ℝ)^e := by positivity
  have ha := Real.log_le_log hA' hu.1
  have hb := Real.log_le_log (hA'.trans_le hu.1) hu.2
  rw [Real.log_mul hA.ne' (by positivity),Real.log_rpow q0] at ha
  rw [Real.log_mul hB.ne' (by positivity),Real.log_rpow q0] at hb
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ (Real.log_pos hq'),div_lt_iff₀ (Real.log_pos hq')]
  constructor
  · linarith [(div_lt_iff₀ he).mp h1]
  · linarith [(div_lt_iff₀ he').mp h2]

def plusOne (k : ℕ) : ℤ[X] := X^k+1

theorem plusOne_shift (k : ℕ) : plusOne k = shifted k 1 1 0 1 := by
  simp [plusOne,shifted]

theorem plusOne_degree (k : ℕ) : (plusOne k).natDegree = k := by
  rw [plusOne_shift,shifted_degree k zero_lt_one zero_lt_one]

theorem plusOne_eval (k : ℕ) (q : ℕ) : (plusOne k).eval (q:ℤ) = ((q^k+1:ℕ):ℤ) := by
  simp [plusOne]

theorem plusOne_modulus (k : ℕ) (q : ℕ) : modulus (plusOne k) q = q^k+1 := by
  rw [modulus,plusOne_eval,Int.toNat_natCast]

theorem plusOne_input {Q : ℝ} (hq : 1 ≤ Q) (k : ℕ) :
    (inputs (plusOne k) Q).Nonempty := by
  refine ⟨1,(mem_inputs (zero_le_one.trans hq)).mpr ⟨le_rfl,by simpa,?_⟩⟩
  rw [plusOne_eval]; positivity

theorem cubic_lower :
    ∃ A : ℝ, 0 < A ∧ ∀ q : ℕ, 2 ≤ q →
      A*(q:ℝ)^(14/3:ℝ) ≤ delta (X^3+1) q (q^4) := by
  obtain ⟨A,hA,h⟩ := shifted_lower (k := 3) (by decide) zero_lt_one zero_lt_one 0 one_ne_zero
  rw [← plusOne_shift] at h
  refine ⟨A,hA,?_⟩
  intro q hq
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (1:ℝ) ≤ q := by linarith
  have h' := h q h2 (plusOne_input h1 3) (q^4) (by rw [Nat.cast_pow])
  rw [Nat.cast_pow] at h'
  have ht := (critical_term (k := 3) (by decide) h1).1
  rw [show (↑(3:ℕ):ℝ)+2-1/(↑(3:ℕ):ℝ) = 14/3 by norm_num] at ht
  exact (mul_le_mul_of_nonneg_left ht hA.le).trans h'

theorem cubic_upper (V : TwoDimVojtaReduction) (W : CurveIntegralParametrisation)
    {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℕ, 2 ≤ q →
      delta (X^3+1) q (q^4) ≤ B*(q:ℝ)^(14/3+ε) := by
  obtain ⟨B,hB,h⟩ := proposition_three V W (by decide) (plusOne_degree 3) he
  rw [show (↑(3:ℕ):ℝ)+2-1/(↑(3:ℕ):ℝ) = 14/3 by norm_num] at h
  exact ⟨B,hB,fun q hq => h q (by exact_mod_cast hq) (q^4)
    (by have : 0 < q := by omega
        positivity) (by rw [Nat.cast_pow])⟩

/-- Exact meaning of the exponent 14/3 with a term tending to zero. -/
theorem cubic_limit (V : TwoDimVojtaReduction) (W : CurveIntegralParametrisation) :
    Tendsto (fun q : ℕ => Real.log (delta (X^3+1) q (q^4))/Real.log q)
      atTop (𝓝 (14/3:ℝ)) := by
  apply log_order
  intro ε he
  obtain ⟨A,hA,hl⟩ := cubic_lower
  obtain ⟨B,hB,hu⟩ := cubic_upper V W he
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [eventually_ge_atTop 2] with q hq
  exact ⟨hl q hq,hu q hq⟩

end PolySieve

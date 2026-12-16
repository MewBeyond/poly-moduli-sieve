import PolySieve.Order
import PolySieve.Padding

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


variable {N T Q A D : ℝ} {k : ℕ}

theorem mainTerm_grow (k : ℕ) (Q : ℝ) (hn : 0 < N)
    (ht : N ≤ T) (hd : T ≤ D*N) (ha : 1 ≤ A) :
    mainTerm k (A*Q) T ≤ D*A^2*mainTerm k Q N := by
  have hd0 : 0 < D := pos_of_mul_pos_left ((hn.trans_le ht).trans_le hd) hn.le
  have h : extra k (A*Q) T ≤ A^2*extra k Q N := by
    unfold extra
    rw [mul_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow hn.le ht (by positivity))
  rw [mainTerm_eq _ _ (hn.trans_le ht),mainTerm_eq _ _ hn]
  have h' : 1+extra k (A*Q) T ≤ A^2*(1+extra k Q N) := by
    rw [mul_add,mul_one]
    exact add_le_add (one_le_pow₀ ha) h
  exact (mul_le_mul hd h' (add_nonneg zero_le_one (extra_nonneg _ _ (hn.le.trans ht)))
    (by positivity)).trans_eq (by ring)

theorem exponent_nonneg (hk : 1 ≤ k) : 0 ≤ 1-1/(k : ℝ) := by
  rw [sub_nonneg,one_div]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hk)

theorem extra_critical (hk : 1 ≤ k) (hq : 0 < Q) :
    extra k Q (Q^(k+1)) = Q^(1-1/(k : ℝ)) := by
  rw [extra,pow_succ Q k,Real.mul_rpow (by positivity) hq.le,one_div,
    Real.pow_rpow_inv_natCast hq.le (by omega),Real.rpow_sub hq,Real.rpow_one]
  field_simp

theorem critical_term (hk : 1 ≤ k) (hq : 1 ≤ Q) :
    Q^((k:ℝ)+2-1/(k:ℝ)) ≤ mainTerm k Q (Q^(k+1)) ∧
    mainTerm k Q (Q^(k+1)) ≤ 2*Q^((k:ℝ)+2-1/(k:ℝ)) := by
  have hp := zero_lt_one.trans_le hq
  rw [mainTerm_eq _ _ (pow_pos hp _),extra_critical hk hp,
    show (k:ℝ)+2-1/(k:ℝ) = ↑(k+1:ℕ)+(1-1/(k:ℝ)) by push_cast; ring,
    Real.rpow_add hp,Real.rpow_natCast]
  have h := Real.one_le_rpow hq (exponent_nonneg hk)
  constructor
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  · rw [mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem round_up (hx : 1 ≤ N) : (⌈N⌉₊ : ℝ) ≤ 2*N := by
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx)]

theorem rounded_mainTerm (hk : 1 ≤ k) (hq : 1 ≤ Q) :
    mainTerm k Q ⌈Q^(k+1)⌉₊ ≤ 4*Q^((k:ℝ)+2-1/(k:ℝ)) := by
  have hx := one_le_pow₀ hq (n := k+1)
  have h := mainTerm_grow k Q (zero_lt_one.trans_le hx) (Nat.le_ceil _)
    (round_up hx) (le_refl 1)
  rw [one_mul,one_pow,mul_one] at h
  linarith [(critical_term hk hq).2]

/-- Proposition 3 with the endpoint included. -/
theorem proposition_three (V : TwoDimVojtaReduction) (W : CurveIntegralParametrisation)
    {f : ℤ[X]} (hk : 2 ≤ k) (hf : f.natDegree = k) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ Q : ℝ, 2 ≤ Q → ∀ n : ℕ, 0 < n → (n : ℝ) ≤ Q^(k+1) →
      delta f Q n ≤ B*Q^((k:ℝ)+2-1/(k:ℝ)+ε) := by
  subst k
  obtain ⟨B,hB,hh⟩ := delta_upper V W hk he
  refine ⟨4*B,by positivity,?_⟩
  intro Q hq n hn hu
  have h1 : 1 ≤ Q := by linarith
  have h0 : 0 < Q := by linarith
  have hr := Nat.le_ceil (Q^(f.natDegree+1))
  have h' : n ≤ ⌈Q^(f.natDegree+1)⌉₊ := by exact_mod_cast hu.trans hr
  rw [Real.rpow_add h0]
  refine ((best_mono (inputs f Q) (modulus f) hn h').trans (hh _ h1 _ hr)).trans ?_
  exact (mul_le_mul_of_nonneg_left (rounded_mainTerm (show 1 ≤ f.natDegree by omega) h1)
    (by positivity : 0 ≤ B*Q^ε)).trans_eq (by ring)

end PolySieve

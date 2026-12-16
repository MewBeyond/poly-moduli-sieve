import PolySieve.Multiplicity

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


variable {h l : ℕ} {Q ε : ℝ} {N : ℕ}

theorem stretch_length (h l : ℕ) (hq : 2 ≤ Q) (hn : Q^(h*l+l) ≤ (N:ℝ)) :
    N ≤ 2^(h*l+l)*N ∧ ((2*Q)^l)^(h+1) ≤ ((2^(h*l+l)*N:ℕ):ℝ) ∧
    mainTerm h ((2*Q)^l) ((2^(h*l+l)*N:ℕ):ℝ) ≤
      2^(h*l+l)*(2^l)^2*mainTerm h (Q^l) N := by
  have h0 : 0 < Q := by linarith
  have hn' : (0:ℝ) < N := (pow_pos h0 _).trans_le hn
  have hs : N ≤ 2^(h*l+l)*N :=
    le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ (by decide))
  refine ⟨hs,?_,?_⟩
  · rw [← pow_mul,show l*(h+1) = h*l+l by ring,mul_pow]
    push_cast
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  · rw [mul_pow]
    apply mainTerm_grow h _ hn' (by exact_mod_cast hs) _ (one_le_pow₀ (by norm_num))
    push_cast; exact le_rfl

theorem box_upper (V : TwoDimVojtaReduction) (W : CurveIntegralParametrisation)
    (hh : 2 ≤ h) (hl : 1 ≤ l) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ Q : ℝ, 2 ≤ Q → ∀ N : ℕ, Q^(h*l+l) ≤ (N:ℝ) →
      boxDelta h l Q N ≤ B*Q^ε*mainTerm h (Q^l) N := by
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl
  have he' : 0 < ε/2 := by positivity
  obtain ⟨K,hK,hk⟩ := multiplicity hl he'
  obtain ⟨B,hB,hb⟩ := theorem_one V W hh (plusOne_degree h)
    (by positivity : 0 < ε/2/l)
  let D : ℝ := 2^(h*l+l)*(2^l)^2
  refine ⟨K*B*2^(ε/2)*D,by unfold D; positivity,?_⟩
  intro Q hq N hn
  have h0 : 0 < Q := by linarith
  have hN := length_pos (by linarith) hn
  have ht : 2 ≤ (2*Q)^l := le_trans (by linarith : 2 ≤ 2*Q)
    (le_self_pow₀ (by linarith) (by omega))
  obtain ⟨hst,hT,hm⟩ := stretch_length h l hq hn
  have ha := hk h (by omega) Q hq
  have hu : delta (plusOne h) ((2*Q)^l) (2^(h*l+l)*N) ≤
      B*((2*Q)^l)^(ε/2/l)*(D*mainTerm h (Q^l) N) :=
    (hb _ ht _ hT).1.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have hterm := mainTerm_nonneg h (Q^l) (Nat.cast_nonneg N)
  have hd : 0 < D := by unfold D; positivity
  refine (box_comparison h l hq hN hst).trans
    ((mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq ?_))
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2*Q),
    mul_div_cancel₀ _ hl0.ne',Real.mul_rpow (by norm_num) h0.le]
  have hpow : Q^ε = Q^(ε/2)*Q^(ε/2) := by rw [← Real.rpow_add h0,add_halves]
  rw [hpow]
  ring

end PolySieve

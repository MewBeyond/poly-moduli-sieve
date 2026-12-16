import PolySieve.GlobalCount

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open RadicalSieve
open scoped Real

def extra (k : ℕ) (Q N : ℝ) : ℝ := Q^2/N^(1/(k : ℝ))

def mainTerm (k : ℕ) (Q N : ℝ) : ℝ := N + Q^2*N^(1-1/(k : ℝ))

variable {N Q : ℝ} {k : ℕ}

theorem extra_nonneg (k : ℕ) (Q : ℝ) (hn : 0 ≤ N) : 0 ≤ extra k Q N := by
  unfold extra; positivity

theorem mainTerm_nonneg (k : ℕ) (Q : ℝ) (hn : 0 ≤ N) : 0 ≤ mainTerm k Q N := by
  unfold mainTerm; positivity

theorem mainTerm_eq (k : ℕ) (Q : ℝ) (hn : 0 < N) :
    mainTerm k Q N = N*(1+extra k Q N) := by
  rw [mainTerm,extra,Real.rpow_sub hn,Real.rpow_one]; ring

theorem extra_pow (hk : 0 < k) (Q : ℝ) (hn : 0 < N) :
    extra k Q N ^ k * N = Q^(2*k) := by
  rw [extra,div_pow,one_div,Real.rpow_inv_natCast_pow hn.le hk.ne',
    div_mul_cancel₀ _ hn.ne',pow_mul]

theorem scale_feasible (hk : 0 < k) (Q : ℝ) (hn : 0 < N) :
    Q^(2*k) ≤ (1+extra k Q N)^k*N := by
  rw [← extra_pow hk Q hn]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (extra_nonneg k Q hn.le) (le_add_of_nonneg_left zero_le_one) _) hn.le

theorem length_pos {n : ℕ} (hq : 1 ≤ Q) (hn : Q^k ≤ (n : ℝ)) : 0 < n :=
  (Nat.cast_pos (α := ℝ)).mp ((zero_lt_one.trans_le (one_le_pow₀ hq)).trans_le hn)

/-- Theorem 1, also valid here for degree two. -/
theorem delta_upper (V : TwoDimVojtaReduction) (W : CurveIntegralParametrisation)
    {f : ℤ[X]} (hf : 2 ≤ f.natDegree) {ε : ℝ} (he : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ N : ℕ, Q^(f.natDegree+1) ≤ (N : ℝ) →
      delta f Q N ≤ C₀*Q^ε*mainTerm f.natDegree Q N := by
  obtain ⟨A,hA,hb⟩ := cluster_bound V W hf he
  refine ⟨(1+4*π)*A,by positivity,?_⟩
  intro Q hq N hn
  have hN := length_pos hq hn
  have n0 : (0:ℝ) < N := by exact_mod_cast hN
  have hR : 1 ≤ 1+extra f.natDegree Q N :=
    le_add_of_nonneg_right (extra_nonneg _ _ n0.le)
  have hL : 0 ≤ A*Q^ε*(1+extra f.natDegree Q N) :=
    mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg (zero_le_one.trans hq) _)) (zero_le_one.trans hR)
  apply best_le hN
  intro M z
  refine (sample hN hL (fun θ => hb Q N _ θ hq hn hR
    (scale_feasible (by omega) Q n0)) M z).trans_eq ?_
  rw [mainTerm_eq _ _ n0]; ring

/-- Both the optimal constant and the inequality for every complex sequence. -/
theorem theorem_one (V : TwoDimVojtaReduction) (W : CurveIntegralParametrisation)
    {f : ℤ[X]} (hk : 2 ≤ k) (hf : f.natDegree = k) {ε : ℝ} (he : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ Q : ℝ, 2 ≤ Q → ∀ N : ℕ, Q^(k+1) ≤ (N : ℝ) →
      delta f Q N ≤ C₀*Q^ε*((N:ℝ)+Q^2*(N:ℝ)^(1-1/(k:ℝ))) ∧
      ∀ (M : ℤ) (z : ℤ → ℂ), polySum f Q M N z ≤
        C₀*Q^ε*((N:ℝ)+Q^2*(N:ℝ)^(1-1/(k:ℝ)))*energy M N z := by
  subst k
  obtain ⟨C₀,hc,h⟩ := delta_upper V W hk he
  refine ⟨C₀,hc,?_⟩
  intro Q hq N hn
  have h1 : 1 ≤ Q := by linarith
  have hu := h Q h1 N hn
  exact ⟨hu,fun M z => (family_le _ _ M z (length_pos h1 hn)).trans
    (mul_le_mul_of_nonneg_right hu (energy_nonneg ..))⟩

end PolySieve

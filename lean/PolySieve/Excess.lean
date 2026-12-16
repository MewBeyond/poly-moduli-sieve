import PolySieve.Box

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


def criticalN (h l : ℕ) (Q : ℝ) : ℕ := ⌈Q^(h*l+l)⌉₊

def gainExp (h l : ℕ) : ℝ := (l:ℝ)*(1-1/(h:ℝ))

def benchmark (h l : ℕ) (Q : ℝ) : ℝ :=
  (rStar h l Q:ℝ)*((criticalN h l Q:ℝ)+Q^(h*l+l))

variable {h l : ℕ} {Q ε : ℝ}

theorem benchmark_pos (h l : ℕ) (hq : 2 ≤ Q) : 0 < benchmark h l Q := by
  have h0 : 0 < Q := by linarith
  have hr := rStar_pos h l hq
  unfold benchmark
  positivity

theorem gain_pos (hh : 2 ≤ h) (hl : 1 ≤ l) : 0 < gainExp h l := by
  have h1 : (1:ℝ) < h := by exact_mod_cast hh
  have h0 : (0:ℝ) < h := by linarith
  exact mul_pos (by exact_mod_cast hl) (sub_pos.mpr ((div_lt_one h0).mpr h1))

theorem critical_extra (hh : 1 ≤ h) (l : ℕ) (hq : 0 < Q) :
    extra h (Q^l) (Q^(h*l+l)) = Q^gainExp h l := by
  rw [show h*l+l = l*(h+1) by ring,pow_mul,extra_critical hh (pow_pos hq _),
    gainExp,Real.rpow_natCast_mul hq.le]

theorem critical_main_lower (hh : 1 ≤ h) (l : ℕ) (hq : 0 < Q) :
    Q^gainExp h l * Q^(h*l+l) ≤ mainTerm h (Q^l) (criticalN h l Q) := by
  have ht : Q^(h*l+l) ≤ (criticalN h l Q:ℝ) := Nat.le_ceil _
  have h0 := pow_pos hq (h*l+l)
  calc
    _ ≤ mainTerm h (Q^l) (Q^(h*l+l)) := by
      rw [mainTerm_eq _ _ h0,critical_extra hh _ hq,mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) h0.le
    _ ≤ _ := by
      unfold mainTerm
      exact add_le_add ht (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow h0.le ht (exponent_nonneg hh)) (by positivity))

theorem benchmark_upper (hl : 1 ≤ l) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℕ, 1 ≤ h → ∀ Q : ℝ, 2 ≤ Q →
      benchmark h l Q ≤ K*Q^ε*Q^(h*l+l) := by
  obtain ⟨K,hK,hk⟩ := multiplicity hl he
  refine ⟨3*K,by positivity,?_⟩
  intro h hh Q hq
  have h0 : 0 < Q := by linarith
  have ht : (criticalN h l Q:ℝ) ≤ 2*Q^(h*l+l) := round_up (one_le_pow₀ (by linarith))
  unfold benchmark
  refine (mul_le_mul (hk h hh Q hq) (add_le_add ht (le_refl (Q^(h*l+l))))
    (by positivity) (by positivity)).trans_eq ?_
  ring

/-- Quantitative obstruction at the rounded critical length, without geometric inputs. -/
theorem critical_excess (hh : 1 ≤ h) (hl : 1 ≤ l) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ Q : ℝ, 2 ≤ Q →
      A*Q^(gainExp h l-ε) ≤ boxDelta h l Q (criticalN h l Q)/benchmark h l Q := by
  obtain ⟨B,hB,hb⟩ := box_lower hl
  obtain ⟨K,hK,hk⟩ := benchmark_upper hl he
  refine ⟨B/K,by positivity,?_⟩
  intro Q hq
  have h0 : 0 < Q := by linarith
  apply (le_div_iff₀ (benchmark_pos h l hq)).mpr
  calc
    _ ≤ B/K*Q^(gainExp h l-ε)*(K*Q^ε*Q^(h*l+l)) :=
      mul_le_mul_of_nonneg_left (hk h hh Q hq) (by positivity)
    _ = B*(Q^gainExp h l*Q^(h*l+l)) := by
      rw [Real.rpow_sub h0]
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (critical_main_lower hh l h0) hB.le).trans
      (hb h hh Q hq _ (Nat.le_ceil _))

end PolySieve

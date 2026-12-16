import PolySieve.Products
import Mathlib.Algebra.MvPolynomial.Degrees

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


def companion (h l : ℕ) : MvPolynomial (Fin l) ℤ :=
  (∏ i, MvPolynomial.X i)^h + 1

theorem companion_eval (h l : ℕ) (x : Tuple l) :
    MvPolynomial.eval (fun i => (x i : ℤ)) (companion h l) = (productModulus h x:ℤ) := by
  simp [companion,productModulus,productValue,map_prod]

theorem companion_degree (h l : ℕ) : (companion h l).totalDegree = h*l := by
  let s : Fin l →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => h
  let P := MvPolynomial.monomial s (1:ℤ)
  have he : companion h l = P+1 := by
    have ht := Finsupp.prod_fintype s
      (fun i n => (MvPolynomial.X i : MvPolynomial (Fin l) ℤ)^n) (by simp)
    rw [Finsupp.prod,MvPolynomial.prod_X_pow_eq_monomial] at ht
    simp only [s,Finsupp.equivFunOnFinite_symm_apply_toFun,Finset.prod_pow] at ht
    rw [companion,← ht]
  have hd : P.totalDegree = h*l := by
    unfold P
    rw [MvPolynomial.totalDegree_monomial _ one_ne_zero,
      Finsupp.sum_fintype _ _ (by simp)]
    simp [s,mul_comm]
  rw [he]
  have hu := MvPolynomial.totalDegree_add P 1
  have hl := MvPolynomial.totalDegree_sub (P+1) 1
  rw [add_sub_cancel_right,hd,MvPolynomial.totalDegree_one,Nat.max_zero] at hl
  rw [hd,MvPolynomial.totalDegree_one,Nat.max_zero] at hu
  exact le_antisymm hu hl

theorem companion_growth (h : ℕ) {l : ℕ} {Q : ℝ} (hq : 2 ≤ Q) {x : Tuple l}
    (hx : x ∈ box l Q) :
    Q^(h*l) ≤ (productModulus h x:ℝ) ∧
    (productModulus h x:ℝ) ≤ (2^(h*l)+1)*Q^(h*l) := by
  have hp : 0 < Q := by linarith
  obtain ⟨hl,hu⟩ := product_range hp hx
  have h1 := pow_le_pow_left₀ (by positivity) hl h
  have h2 := pow_le_pow_left₀ (by positivity) hu h
  rw [← pow_mul,mul_comm l h] at h1
  rw [← pow_mul,mul_comm l h,mul_pow] at h2
  rw [productModulus,Nat.cast_add,Nat.cast_pow,Nat.cast_one,add_mul,one_mul]
  exact ⟨h1.trans (le_add_of_nonneg_right zero_le_one),
    add_le_add h2 (one_le_pow₀ (by linarith))⟩

end PolySieve

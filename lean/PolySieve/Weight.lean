import ModularBoxes.Definitions
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve

variable {R : Type} [CommRing R] {P Q : Bi R} {k d e : ℕ}

/-- The first coordinate has weight one, the second has weight k. -/
def Weight (P : Bi R) (k d : ℕ) : Prop :=
  ∀ i j : ℕ, d < i + k*j → bcoeff P i j = 0

theorem Weight.total (h : Weight P k d) (hk : 1 ≤ k) : DegreeLE P d :=
  fun i j hij => h i j (hij.trans_le (Nat.add_le_add_left
    (Nat.le_mul_of_pos_left j hk) i))

theorem degree_weight (P : Bi R) (d : ℕ) : DegreeLE P d ↔ Weight P 1 d := by
  simp only [DegreeLE,Weight,one_mul]

theorem Weight.mono (h : Weight P k d) (he : d ≤ e) : Weight P k e :=
  fun i j hij => h i j (he.trans_lt hij)

theorem Weight.add (hp : Weight P k d) (hq : Weight Q k d) : Weight (P+Q) k d := by
  intro i j h
  simp only [bcoeff,coeff_add]
  exact (congrArg₂ (· + ·) (hp i j h) (hq i j h)).trans (zero_add _)

theorem bcoeff_sum {α : Type} (s : Finset α) (f : α → Bi R) (i j : ℕ) :
    bcoeff (∑ x ∈ s, f x) i j = ∑ x ∈ s, bcoeff (f x) i j := by
  simp only [bcoeff,finset_sum_coeff]

theorem Weight.sum {α : Type} {s : Finset α} {f : α → Bi R}
    (h : ∀ x ∈ s, Weight (f x) k d) : Weight (∑ x ∈ s, f x) k d := by
  intro i j hij
  rw [bcoeff_sum]
  exact Finset.sum_eq_zero fun x hx => h x hx i j hij

theorem bcoeff_mul (P Q : Bi R) (i j : ℕ) :
    bcoeff (P*Q) i j = ∑ y ∈ Finset.antidiagonal j, ∑ x ∈ Finset.antidiagonal i,
      bcoeff P x.1 y.1 * bcoeff Q x.2 y.2 := by
  simp only [bcoeff,coeff_mul,finset_sum_coeff]

theorem Weight.mul (hp : Weight P k d) (hq : Weight Q k e) :
    Weight (P*Q) k (d+e) := by
  intro i j hij
  rw [bcoeff_mul]
  apply Finset.sum_eq_zero
  intro y hy
  apply Finset.sum_eq_zero
  intro x hx
  rw [← Finset.mem_antidiagonal.mp hx,← Finset.mem_antidiagonal.mp hy,mul_add] at hij
  by_cases h : d < x.1+k*y.1
  · rw [hp _ _ h,zero_mul]
  · rw [hq _ _ (by omega),mul_zero]

theorem Weight.top_mul (hp : Weight P k d) (hq : Weight Q k e) :
    bcoeff (P*Q) (d+e) 0 = bcoeff P d 0 * bcoeff Q e 0 := by
  rw [bcoeff,mul_coeff_zero,coeff_mul,Finset.sum_eq_single_of_mem (d,e)
    (Finset.mem_antidiagonal.mpr rfl)]
  · rfl
  · rintro ⟨i,j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    change i+j = d+e at hij
    change (i,j) ≠ (d,e) at hne
    change bcoeff P i 0 * bcoeff Q j 0 = 0
    by_cases h : d < i
    · rw [hp _ _ (by omega),zero_mul]
    · rw [hq _ _ (by rw [mul_zero]; by_contra! he; exact hne (Prod.ext (by dsimp;omega)
          (by dsimp;omega))),mul_zero]

theorem weight_C {p : R[X]} (h : p.natDegree ≤ d) : Weight (C p) k d := by
  intro i j hij
  by_cases hj : j = 0
  · subst j
    simp only [bcoeff,coeff_C_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · simp [bcoeff,coeff_C,hj]

theorem weight_CC (a : R) : Weight (CC a) k 0 :=
  weight_C (natDegree_C _).le

theorem weight_Y : Weight (Y : Bi R) k k := by
  intro i j h
  by_cases hj : j = 1
  · subst j
    simp [bcoeff,coeff_one,show i ≠ 0 by omega]
  · simp [bcoeff,coeff_X,Ne.symm hj]

theorem Weight.pow (hp : Weight P k d) (n : ℕ) : Weight (P^n) k (d*n) := by
  induction n with
  | zero =>
    rw [pow_zero,mul_zero]
    simpa [CC] using weight_CC (k := k) (1 : R)
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact ih.mul hp

theorem Weight.top_pow (hp : Weight P k d) (n : ℕ) :
    bcoeff (P^n) (d*n) 0 = (bcoeff P d 0)^n := by
  induction n with
  | zero => simp [bcoeff]
  | succ n ih => rw [pow_succ,Nat.mul_succ,(hp.pow n).top_mul hp,ih,pow_succ]

theorem row_degree (h : DegreeLE P d) (j : ℕ) :
    (P.coeff j).natDegree ≤ d-j := by
  exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => h i j (by omega)

theorem col_degree (h : DegreeLE P d) : P.natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  ext i
  rw [coeff_zero]
  exact h i j (by omega)

theorem triangle (h : DegreeLE P d) :
    P = ∑ j ∈ Finset.range (d+1), ∑ i ∈ Finset.range (d-j+1),
      CC (bcoeff P i j) * (C X)^i * Y^j := by
  calc
    P = ∑ j ∈ Finset.range (d+1), C (P.coeff j) * Y^j :=
      P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (col_degree h))
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => rw [(P.coeff j).as_sum_range_C_mul_X_pow'
        (Nat.lt_succ_of_le (row_degree h j))]
      simp only [map_sum, map_mul, map_pow, Finset.sum_mul, CC, bcoeff]

theorem triangle_eval (h : DegreeLE P d) (x y : R) :
    P.evalEval x y = ∑ j ∈ Finset.range (d+1), ∑ i ∈ Finset.range (d-j+1),
      bcoeff P i j * x^i * y^j := by
  conv_lhs => rw [triangle h]
  simp only [evalEval_finset_sum,evalEval_mul,eval_C,evalEval_pow,evalEval_C,
    eval_X,evalEval_X]

end PolySieve

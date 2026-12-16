import PolySieve.Change
import PolySieve.RadicalBudget

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve

def linear (A B c : ℤ) : Bi ℤ := form X A B + CC c

def testPoly (D : ℤ[X]) (A B c : ℤ) : Bi ℤ := (D.map C).comp (linear A B c)

theorem linear_eval (A B c x y : ℤ) :
    (linear A B c).evalEval x y = A*x+B*y+c := by
  rw [linear,evalEval_add,form_eval,eval_X,evalEval_CC]

theorem linear_row (A B c y : ℤ) :
    (linear A B c).eval (C y) = C A * X + C B * C y + C c := by
  simp only [linear,form,CC,eval_add,eval_C,eval_mul,eval_X]

theorem test_row (D : ℤ[X]) (A B c y : ℤ) :
    (testPoly D A B c).eval (C y) = D.comp ((linear A B c).eval (C y)) := by
  rw [testPoly,eval_comp,eval_map]
  rfl

theorem test_expansion (D : ℤ[X]) (A B c : ℤ) :
    testPoly D A B c = ∑ i ∈ Finset.range (D.natDegree+1),
      CC (D.coeff i) * linear A B c ^ i := by
  unfold testPoly
  conv_lhs => rw [D.as_sum_range_C_mul_X_pow]
  rw [Polynomial.map_sum,sum_comp]
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    mul_comp,C_comp,pow_comp,X_comp,CC]

theorem test_eval (D : ℤ[X]) (A B c x y : ℤ) :
    (testPoly D A B c).evalEval x y = D.eval (A*x+B*y+c) := by
  rw [test_expansion]
  conv_rhs => rw [D.as_sum_range_C_mul_X_pow]
  simp only [evalEval_finset_sum,evalEval_mul,evalEval_pow,evalEval_CC,linear_eval,
    eval_finset_sum,eval_mul,eval_pow,eval_C,eval_X]

theorem test_du (D : ℤ[X]) (A B c x y : ℤ) :
    du (testPoly D A B c) (x,y) = A * (derivative D).eval (A*x+B*y+c) := by
  simp only [du,test_row,linear_row,derivative_comp,derivative_add,derivative_C_mul_X,
    ← map_mul,derivative_C,add_zero,eval_mul,eval_C,eval_comp,eval_add,eval_X]

theorem test_dv (D : ℤ[X]) (A B c x y : ℤ) :
    dv (testPoly D A B c) (x,y) = B * (derivative D).eval (A*x+B*y+c) := by
  have he : derivative (linear A B c) = CC B := by
    simp [linear,form,CC]
  change (derivative ((D.map C).comp (linear A B c))).evalEval x y = _
  rw [derivative_comp,he,derivative_map,evalEval_mul,evalEval_CC]
  rw [← test_eval]
  rfl

theorem linear_weight (A B c : ℤ) : Weight (linear A B c) 1 1 :=
  (form_weight (natDegree_X (R := ℤ)).le A B).add ((weight_CC c).mono (by decide))

theorem test_degree (D : ℤ[X]) (A B c : ℤ) :
    DegreeLE (testPoly D A B c) D.natDegree := by
  rw [test_expansion,degree_weight]
  apply Weight.sum
  intro i hi
  rw [Finset.mem_range] at hi
  exact ((weight_CC _).mul ((linear_weight A B c).pow i)).mono (by omega)

theorem test_hit {f : ℤ[X]} (data : CriticalData f) {U W R ξ : ℝ}
    {A B c q u v : ℤ} (hab : A.gcd B = 1) (he : f.eval q = A*u+B*v+c)
    (hj : data.D.eval (f.eval q) ≠ 0) (hi : InRange U W (u,v))
    (h : data.loss * (U*W*R^ξ) < |(((derivative f).eval q : ℤ) : ℝ)|) :
    LargeDen (testPoly data.D A B c) ∅ R ξ U W (u,v) := by
  have ht : value (testPoly data.D A B c) (u,v) = data.D.eval (f.eval q) := by
    rw [he]
    exact test_eval _ _ _ _ _ _
  exact data.hit hi hab ht (ht ▸ hj) (by rw [he,test_du]) (by rw [he,test_dv]) h

end PolySieve

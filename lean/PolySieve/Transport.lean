import PolySieve.Direction

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve

variable {P : Bi ℚ} {U V : Bi ℂ} {k d : ℕ}

def transport (P : Bi ℚ) (d : ℕ) (U V : Bi ℂ) : Bi ℂ :=
  ∑ j ∈ Finset.range (d+1), ∑ i ∈ Finset.range (d-j+1),
    CC ((bcoeff P i j : ℚ) : ℂ) * U^i * V^j

theorem transport_weight (P : Bi ℚ) (d : ℕ) (hu : Weight U k k) (hv : Weight V k k) :
    Weight (transport P d U V) k (k*d) := by
  apply Weight.sum
  intro j hj
  apply Weight.sum
  intro i hi
  rw [Finset.mem_range] at hj hi
  refine (((weight_CC _).mul (hu.pow i)).mul (hv.pow j)).mono ?_
  rw [zero_add,← Nat.mul_add]
  exact Nat.mul_le_mul_left k (by omega)

theorem transport_top (P : Bi ℚ) (d : ℕ) (hk : 0 < k)
    (hu : Weight U k k) (hv : Weight V k k)
    (x : ℂ) (he : bcoeff U k 0 = x * bcoeff V k 0) :
    bcoeff (transport P d U V) (k*d) 0 =
      (direction P d).eval x * bcoeff V k 0 ^ d := by
  rw [transport,bcoeff_sum,direction,eval_finset_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Finset.mem_range] at hj
  rw [bcoeff_sum,Finset.sum_eq_single_of_mem (d-j) (Finset.mem_range.mpr (by omega))]
  · let a : ℂ := ((bcoeff P (d-j) j : ℚ) : ℂ)
    have ht := ((weight_CC a).mul (hu.pow (d-j))).top_mul (hv.pow j)
    rw [(weight_CC a).top_mul (hu.pow (d-j)),hu.top_pow,hv.top_pow,he,
      zero_add,← Nat.mul_add,Nat.sub_add_cancel (by omega : j ≤ d)] at ht
    rw [ht,eval_mul,eval_C,eval_pow,eval_X,mul_pow]
    rw [show bcoeff (CC a) 0 0 = a by simp [bcoeff,CC]]
    calc
      a * (x^(d-j)*bcoeff V k 0 ^ (d-j)) * bcoeff V k 0^j =
          a * x^(d-j) * bcoeff V k 0 ^ (d-j+j) := by rw [pow_add]; ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : j ≤ d)]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    apply ((weight_CC _).mul (hu.pow i) |>.mul (hv.pow j))
    rw [zero_add,← Nat.mul_add,mul_zero,add_zero]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hk

theorem transport_eval (hp : DegreeLE P d) {x y : ℂ} {a b : ℤ}
    (hu : U.evalEval x y = (a : ℂ)) (hv : V.evalEval x y = (b : ℂ))
    (hi : Incident P (a,b)) :
    (transport P d U V).evalEval x y = 0 := by
  have h := congrArg (Rat.cast : ℚ → ℂ) (show P.evalEval (a : ℚ) (b : ℚ) = 0 from hi)
  rw [triangle_eval hp] at h
  push_cast at h
  simpa only [transport,evalEval_finset_sum,evalEval_mul,evalEval_CC,evalEval_pow,hu,hv]
    using h

end PolySieve

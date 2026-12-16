import PolySieve.Transport
import ModularBoxes.RootDistance

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve

variable {R : Type} [CommRing R] {k r : ℕ}

def form (p : R[X]) (a b : R) : Bi R := C (C a * p) + CC b * Y

theorem form_weight {p : R[X]} (hp : p.natDegree ≤ k) (a b : R) :
    Weight (form p a b) k k := by
  have hw := (weight_CC b).mul (weight_Y (k := k))
  rw [zero_add] at hw
  exact (weight_C ((natDegree_C_mul_le ..).trans hp)).add hw

theorem form_top (p : R[X]) (a b : R) (k : ℕ) :
    bcoeff (form p a b) k 0 = a * p.coeff k := by
  simp [form,bcoeff,CC,mul_coeff_zero]

theorem form_eval (p : R[X]) (a b x y : R) :
    (form p a b).evalEval x y = a * p.eval x + b*y := by
  simp only [form,evalEval_add,evalEval_mul,evalEval_X,evalEval_C,eval_mul,eval_C]

theorem shear_inverse (A B z s u v : ℂ) (he : z = A*u+B*v)
    (hd : B-s*A ≠ 0) :
    (-s * (B-s*A)⁻¹) * z + (B * (B-s*A)⁻¹) * (u+s*v) = u ∧
    (B-s*A)⁻¹ * z + (-A * (B-s*A)⁻¹) * (u+s*v) = v := by
  rw [he]
  constructor <;> field_simp <;> ring

/-- The rational change of variables, viewed over C. Multiplying by a fixed
denominator is unnecessary for the input on affine curves. -/
theorem change_coordinates {f : ℤ[X]} (hf : 1 ≤ f.natDegree)
    {P : Bi ℚ} (hp : P ≠ 0) (hr : DegreeLE P r)
    {A B : ℤ} (c : ℤ) (hab : A.gcd B = 1) :
    ∃ s : ℕ, s ≤ r+1 ∧ ∃ d ≤ f.natDegree*r, ∃ H : Bi ℂ,
      Weight H f.natDegree d ∧ bcoeff H d 0 ≠ 0 ∧
      ∀ q u v : ℤ, f.eval q = A*u+B*v+c → Incident P (u,v) →
        Incident H (q,u+s*v) := by
  obtain ⟨d,hd,hp',s,hs,hδ,hdir⟩ := choose_direction hp hr hab
  let k := f.natDegree
  let δ := (B : ℂ) - s*(A : ℂ)
  let g := overField ℂ f - C (c : ℂ)
  have hg : g.natDegree = k := by unfold g; rw [natDegree_sub_C,degree_over]
  have hg' : g.coeff k ≠ 0 := by
    rw [← hg,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun h => by rw [h,natDegree_zero] at hg; unfold k at hg; omega)
  let U := form g (-(s : ℂ)*δ⁻¹) (B*δ⁻¹)
  let V := form g δ⁻¹ (-(A : ℂ)*δ⁻¹)
  have hu : Weight U k k := form_weight hg.le _ _
  have hv : Weight V k k := form_weight hg.le _ _
  refine ⟨s,by omega,k*d,Nat.mul_le_mul_left k hd,transport P d U V,
    transport_weight P d hu hv,?_,?_⟩
  · have he : bcoeff U k 0 = -(s : ℂ) * bcoeff V k 0 := by
      unfold U V
      rw [form_top,form_top,mul_assoc]
    rw [transport_top P d hf hu hv _ he]
    exact mul_ne_zero hdir (pow_ne_zero d (by
      unfold V
      rw [form_top]
      exact mul_ne_zero (inv_ne_zero hδ) hg'))
  · intro q u v he hi
    have hz : g.eval (q : ℂ) = (A : ℂ)*u+B*v := by
      unfold g
      rw [eval_sub,eval_over,eval_C,he]
      push_cast
      ring
    have ht := shear_inverse _ _ _ _ _ _ hz hδ
    refine transport_eval (x := (q : ℂ)) (y := ((u+s*v : ℤ) : ℂ))
      (U := U) (V := V) hp' ?_ ?_ hi
    · unfold U
      rw [form_eval]
      push_cast
      exact ht.1
    · unfold V
      rw [form_eval]
      push_cast
      exact ht.2

end PolySieve

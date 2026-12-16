import PolySieve.Pullback
import ModularBoxes.Interfaces

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve

theorem radical_bound {a b t : ℤ} {k : ℕ}
    (hb : b ≠ 0) (ht : t ≠ 0) (h : a ∣ b * t^k) :
    outsideRad ∅ a ≤ b.natAbs * t.natAbs := by
  have hv : b.natAbs * t.natAbs ≠ 0 :=
    mul_ne_zero (Int.natAbs_ne_zero.mpr hb) (Int.natAbs_ne_zero.mpr ht)
  have hs : a.natAbs.primeFactors ⊆ (b.natAbs*t.natAbs).primeFactors := by
    intro p hp
    obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hp
    have hh := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_mul,Int.natAbs_pow] at hh
    refine Nat.mem_primeFactors.mpr ⟨hp,?_,hv⟩
    rcases hp.dvd_mul.mp (hp'.trans hh) with h|h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) _
  unfold outsideRad
  rw [Finset.sdiff_empty]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hv) ((Finset.prod_dvd_prod_of_subset _ _ _ hs).trans
    (Nat.prod_primeFactors_dvd _))

variable {f : ℤ[X]} (c : CriticalData f)

theorem CriticalData.rad_bound (q : ℤ) (hj : c.D.eval (f.eval q) ≠ 0) :
    ((derivative f).eval q).natAbs * outsideRad ∅ (c.D.eval (f.eval q)) ≤
    c.b.natAbs * c.c.natAbs * (c.D.eval (f.eval q)).natAbs := by
  have he := congrArg (eval q) c.eq
  simp only [eval_mul,eval_C,eval_comp] at he
  have ht : c.J₀.eval q ≠ 0 := by
    intro h
    rw [h,mul_zero] at he
    exact mul_ne_zero c.nz hj he
  have hd := eval_dvd (x := q) c.div
  rw [eval_comp,eval_mul,eval_C,eval_pow] at hd
  refine (Nat.mul_le_mul_left _ (radical_bound c.bnz ht hd)).trans_eq ?_
  have hv := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_mul] at hv
  rw [mul_left_comm,← hv,mul_assoc]

theorem nat_dvd_abs {m : ℕ} {z : ℤ} : m ∣ z.natAbs ↔ (m : ℤ) ∣ z := by
  simpa using (Int.natAbs_dvd_natAbs (a := (m : ℤ)) (b := z))

theorem gcd_res (D : ℤ[X]) (hd : 0 < D.natDegree) (z A B : ℤ) (hab : A.gcd B = 1)
    {m : ℕ} (hm : m ∣ (D.eval z).natAbs)
    (hu : m ∣ (A*(derivative D).eval z).natAbs)
    (hv : m ∣ (B*(derivative D).eval z).natAbs) :
    m ∣ (D.resultant (derivative D)).natAbs := by
  have hb := Int.gcd_eq_gcd_ab A B
  rw [hab,Nat.cast_one] at hb
  have hg : (m : ℤ) ∣ (derivative D).eval z := by
    have h := dvd_add (dvd_mul_of_dvd_left (nat_dvd_abs.mp hu) (A.gcdA B))
      (dvd_mul_of_dvd_left (nat_dvd_abs.mp hv) (A.gcdB B))
    convert h using 1
    linear_combination (derivative D).eval z * hb
  obtain ⟨u,v,he⟩ := resultant_identity (f := D) (g := derivative D) hd le_rfl le_rfl
  have ht := congrArg (eval z) he
  rw [eval_add,eval_mul,eval_mul,eval_C] at ht
  apply nat_dvd_abs.mpr
  rw [← ht]
  exact dvd_add (dvd_mul_of_dvd_right (nat_dvd_abs.mp hm) _) (dvd_mul_of_dvd_right hg _)

def CriticalData.loss : ℝ :=
  ↑(c.b.natAbs * c.c.natAbs * (c.D.resultant (derivative c.D)).natAbs)

theorem CriticalData.loss_pos : 0 < c.loss := by
  unfold CriticalData.loss
  exact_mod_cast Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr c.bnz)
    (Int.natAbs_pos.mpr c.nz)) (Int.natAbs_pos.mpr c.res)

theorem CriticalData.hit {F : Bi ℤ} {z : Point} {U W X₀ ξ : ℝ}
    (hi : InRange U W z) {q A B : ℤ} (hab : A.gcd B = 1)
    (he : value F z = c.D.eval (f.eval q)) (hj : value F z ≠ 0)
    (hu : du F z = A * (derivative c.D).eval (f.eval q))
    (hv : dv F z = B * (derivative c.D).eval (f.eval q))
    (h : c.loss * (U*W*X₀^ξ) < |(((derivative f).eval q : ℤ) : ℝ)|) :
    LargeDen F ∅ X₀ ξ U W z := by
  have hg : commonFactor F z ∣ (c.D.resultant (derivative c.D)).natAbs := by
    rw [commonFactor,hu,hv,he]
    exact gcd_res _ c.degree _ _ _ hab (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have hpos : 0 < (commonFactor F z : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (Int.natAbs_ne_zero.mpr c.res) hg)
  have hr : 0 < (outsideRad ∅ (value F z) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).ne_zero)
  have hb : |(((derivative f).eval q : ℤ) : ℝ)| * (outsideRad ∅ (value F z) : ℝ) *
      (commonFactor F z : ℝ) ≤ c.loss * |(value F z : ℝ)| := by
    rw [← cast_abs,← cast_abs,he,CriticalData.loss]
    push_cast
    have hh := Nat.mul_le_mul (c.rad_bound q (he ▸ hj))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr c.res) hg)
    rw [mul_right_comm (c.b.natAbs * c.c.natAbs)] at hh
    exact_mod_cast hh
  refine ⟨hi,hj,?_⟩
  rw [denominator_eq,lt_div_iff₀ hpos]
  apply lt_of_mul_lt_mul_left _ c.loss_pos.le
  rw [← mul_assoc,← mul_assoc]
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h hr) hpos).trans_le hb

end PolySieve

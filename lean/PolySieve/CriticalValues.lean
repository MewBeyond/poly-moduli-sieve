import PolySieve.Resultant
import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Perfect
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve

/-! The squarefree part of the critical-value resultant. -/

open UniqueFactorizationMonoid

def ratPoly (p : ℤ[X]) : ℚ[X] := p.map (algebraMap ℤ ℚ)

def cx (p : ℚ[X]) : ℂ[X] := p.map (algebraMap ℚ ℂ)

@[simp] theorem deg_rat (p : ℤ[X]) : (ratPoly p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) _

@[simp] theorem deg_cx (p : ℚ[X]) : (cx p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective _

theorem deg_deriv {K : Type} [CommRing K] [IsDomain K] [CharZero K]
    {f : K[X]} (h : 0 < f.natDegree) :
    (derivative f).natDegree = f.natDegree - 1 :=
  natDegree_eq_of_degree_eq_some (degree_derivative_eq f h)

theorem coprime_no_common {f g : ℂ[X]} (hf : f ≠ 0)
    (h : ∀ a : ℂ, f.eval a = 0 → g.eval a ≠ 0) : IsCoprime f g := by
  refine EuclideanDomain.isCoprime_of_dvd (fun e => hf e.1) ?_
  intro z hz _ hzf hzg
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root z (fun e => hz (isUnit_iff_degree_eq_zero.mpr e))
  exact h a (ha.dvd hzf) (ha.dvd hzg)

def criticalRes (f : ℚ[X]) : ℚ[X] :=
  resultant ((derivative f).map C) (f.map C - C X) (derivative f).natDegree f.natDegree

theorem critical_specialise (f : ℚ[X]) (y : ℂ) :
    (cx (criticalRes f)).eval y =
      resultant (derivative (cx f)) (cx f - C y) (derivative f).natDegree f.natDegree := by
  let φ : ℚ[X] →+* ℂ := (aeval y).toRingHom
  have he : φ.comp C = algebraMap ℚ ℂ := by ext a; simp [φ]
  have hx : φ X = y := aeval_X y
  rw [cx,eval_map]
  change φ (criticalRes f) = _
  rw [criticalRes,map_resultant,map_map,he,Polynomial.map_sub,map_map,he,map_C,hx,cx,
    derivative_map]

theorem criticalRes_roots (f : ℚ[X]) (hf : 2 ≤ f.natDegree) (y : ℂ) :
    (cx (criticalRes f)).eval y = 0 ↔
    ∃ x : ℂ, (derivative (cx f)).eval x = 0 ∧ (cx f).eval x = y := by
  have hm : 0 < (derivative f).natDegree := by rw [deg_deriv (by omega)]; omega
  have he : (derivative (cx f)).natDegree = (derivative f).natDegree := by
    rw [cx,derivative_map]; exact deg_cx _
  have hg : (cx f - C y).natDegree ≤ f.natDegree := by rw [natDegree_sub_C,deg_cx]
  rw [critical_specialise]
  constructor
  · intro h
    by_contra! hn
    apply resultant_ne hm he hg _ h
    apply coprime_no_common
    · intro heq
      rw [heq,natDegree_zero] at he
      omega
    · intro a ha
      rw [eval_sub,eval_C,sub_ne_zero]
      exact hn a ha
  · rintro ⟨x,hx,hy⟩
    obtain ⟨u,v,hu⟩ := resultant_identity hm he.le hg
    have h := congrArg (eval x) hu
    simpa [hx,hy] using h.symm

theorem criticalRes_ne (f : ℚ[X]) (hf : 2 ≤ f.natDegree) : criticalRes f ≠ 0 := by
  classical
  let p := derivative (cx f)
  have hp : p ≠ 0 := by
    intro h
    have h' : p.natDegree = f.natDegree - 1 := by
      unfold p
      rw [deg_deriv (by rw [deg_cx]; omega),deg_cx]
    rw [h,natDegree_zero] at h'
    omega
  obtain ⟨y,hy⟩ := Finset.exists_notMem (p.roots.toFinset.image fun x => (cx f).eval x)
  intro hz
  obtain ⟨x,hx,hv⟩ := (criticalRes_roots f hf y).mp (by simp [hz,cx])
  exact hy (Finset.mem_image.mpr ⟨x,Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx),hv⟩)

theorem radical_eval {q : ℚ[X]} (hq : q ≠ 0) (y : ℂ) :
    (cx (radical q)).eval y = 0 ↔ (cx q).eval y = 0 := by
  constructor
  · exact eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ radical_dvd_self)
  · intro h
    have ha : aeval y q = 0 := by rw [aeval_def,eval₂_eq_eval_map]; exact h
    have hi : IsAlgebraic ℚ y := ⟨q,hq,ha⟩
    have hd := (dvd_radical_iff_of_irreducible (minpoly.irreducible hi.isIntegral)
      hq).mpr (minpoly.dvd ℚ y ha)
    apply eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ hd)
    rw [eval_map]
    exact minpoly.aeval ℚ y

open scoped nonZeroDivisors

theorem clear_den (q : ℚ[X]) :
    ∃ (p : ℤ[X]) (c : ℤ), c ≠ 0 ∧ ratPoly p = C (c : ℚ) * q := by
  obtain ⟨⟨c,hc⟩,he⟩ := IsLocalization.integerNormalization_map_to_map ℤ⁰ q
  refine ⟨_,c,mem_nonZeroDivisors_iff_ne_zero.mp hc,he.trans ?_⟩
  ext n
  simp

theorem primitive_den (q : ℚ[X]) (hq : q ≠ 0) :
    ∃ (p : ℤ[X]) (a : ℚ), p.IsPrimitive ∧ a ≠ 0 ∧ ratPoly p = C a * q := by
  obtain ⟨g,b,hb,he⟩ := clear_den q
  have h0 : g ≠ 0 := by
    intro hg
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    rw [hg,ratPoly,Polynomial.map_zero] at he
    exact mul_ne_zero (C_ne_zero.mpr hb') hq he.symm
  have ha : (g.content : ℚ) ≠ 0 := by exact_mod_cast mt content_eq_zero_iff.mp h0
  refine ⟨g.primPart,b/g.content,isPrimitive_primPart _,div_ne_zero
    (by exact_mod_cast hb) ha,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr ha)
  rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ ha,← he,ratPoly,ratPoly]
  conv_rhs => rw [g.eq_C_content_mul_primPart]
  simp

/-- Exactly the distinct finite critical values, over the complex numbers. -/
def CriticalRoots (f D : ℤ[X]) : Prop :=
  ∀ y : ℂ, (cx (ratPoly D)).eval y = 0 ↔
    ∃ x : ℂ, (derivative (cx (ratPoly f))).eval x = 0 ∧ (cx (ratPoly f)).eval x = y

theorem critical_poly (f : ℤ[X]) (hf : 2 ≤ f.natDegree) :
    ∃ D : ℤ[X], D.IsPrimitive ∧ 0 < D.natDegree ∧ (ratPoly D).Separable ∧
      CriticalRoots f D := by
  have hf' : 2 ≤ (ratPoly f).natDegree := by rwa [deg_rat]
  let g := criticalRes (ratPoly f)
  obtain ⟨D,a,hp,ha,he⟩ := primitive_den (radical g) radical_ne_zero
  have hs : (ratPoly D).Separable := by
    rw [he,mul_comm]
    exact (PerfectField.separable_iff_squarefree.mpr squarefree_radical).mul_unit
      ((isUnit_iff_ne_zero.mpr ha).map C)
  have hh : CriticalRoots f D := by
    intro y
    rw [he,show cx (C a * radical g) =
      C (algebraMap ℚ ℂ a) * cx (radical g) by simp [cx],eval_mul,eval_C,
      mul_eq_zero,or_iff_right ((map_ne_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mpr ha)]
    exact (radical_eval (criticalRes_ne _ hf') y).trans (criticalRes_roots _ hf' y)
  refine ⟨D,hp,?_,hs,hh⟩
  let F := cx (ratPoly f)
  have hF : 2 ≤ F.natDegree := by simpa [F] using hf
  have hdeg : 0 < (derivative F).natDegree := by rw [deg_deriv (by omega)]; omega
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _
    (natDegree_pos_iff_degree_pos.mp hdeg).ne'
  have hy := (hh (F.eval x)).mpr ⟨x,hx,rfl⟩
  by_contra! h
  have hd : (cx (ratPoly D)).natDegree = 0 := by rw [deg_cx,deg_rat]; omega
  rw [eq_C_of_natDegree_eq_zero hd,eval_C] at hy
  exact (Polynomial.map_ne_zero (f := algebraMap ℚ ℂ) hs.ne_zero)
    ((eq_C_of_natDegree_eq_zero hd).trans (by rw [hy,C_0]))

end PolySieve

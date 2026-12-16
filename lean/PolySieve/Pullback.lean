import PolySieve.CriticalValues

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve

/-! Multiplicities over the complex numbers and descent of divisibilities. -/

theorem nonzero_deg {R : Type} [Semiring R] {f : R[X]} (h : 0 < f.natDegree) :
    f ≠ 0 := by
  intro e
  simp [e] at h

theorem deriv_order {F D : ℂ[X]} (hf : 0 < F.natDegree) (hd : 0 < D.natDegree)
    (hs : D.Separable) {x : ℂ} (hx : (D.comp F).IsRoot x) :
    rootMultiplicity x (D.comp F) = rootMultiplicity x (derivative F) + 1 := by
  have hn : 0 < (D.comp F).natDegree := by rw [natDegree_comp]; positivity
  have hd0 : derivative (D.comp F) ≠ 0 := fun e =>
    hn.ne' (natDegree_eq_zero_of_derivative_eq_zero e)
  have ht : ¬((derivative D).comp F).IsRoot x := by
    rw [IsRoot.def,eval_comp] at hx ⊢
    simpa only [eval₂_id] using Separable.eval₂_derivative_ne_zero (RingHom.id ℂ)
      hs (x := F.eval x) (by rwa [eval₂_id])
  have hv := derivative_rootMultiplicity_of_root hx
  rw [derivative_comp] at hd0 hv
  rw [rootMultiplicity_mul hd0,rootMultiplicity_eq_zero ht,add_zero] at hv
  have hpos := (rootMultiplicity_pos (nonzero_deg hn)).mpr hx
  omega

theorem pullback_complex {F D : ℂ[X]} (hf : 2 ≤ F.natDegree) (hd : 0 < D.natDegree)
    (hs : D.Separable)
    (hr : ∀ x : ℂ, (derivative F).IsRoot x → (D.comp F).IsRoot x) :
    derivative F ∣ D.comp F ∧ ∀ H : ℂ[X], D.comp F = derivative F * H →
      H.Separable ∧ D.comp F ∣ H^F.natDegree := by
  classical
  have hfp : 0 < F.natDegree := by omega
  have hF : derivative F ≠ 0 := fun e => hfp.ne'
    (natDegree_eq_zero_of_derivative_eq_zero e)
  have hJ : D.comp F ≠ 0 := nonzero_deg (by rw [natDegree_comp]; positivity)
  constructor
  · apply (IsAlgClosed.splits _).dvd_of_roots_le_roots hF
    apply Multiset.le_iff_count.mpr
    intro x
    rw [count_roots,count_roots]
    by_cases hx : (derivative F).IsRoot x
    · rw [deriv_order hfp hd hs (hr x hx)]
      omega
    · rw [rootMultiplicity_eq_zero hx]
      omega
  intro H he
  have hn : derivative F * H ≠ 0 := he ▸ hJ
  have hH := right_ne_zero_of_mul hn
  have horder (x : ℂ) (hx : (D.comp F).IsRoot x) : rootMultiplicity x H = 1 := by
    have h := deriv_order hfp hd hs hx
    rw [he,rootMultiplicity_mul hn] at h
    omega
  constructor
  · rw [separable_def]
    apply coprime_no_common hH
    intro x hx he'
    have hv := derivative_rootMultiplicity_of_root (p := H) (t := x) hx
    have hj : (D.comp F).IsRoot x := by rw [he,IsRoot.def,eval_mul,hx,mul_zero]
    have hpos := (rootMultiplicity_pos hH).mpr (show H.IsRoot x from hx)
    have h1 : H.natDegree ≠ 0 := by
      intro h
      rw [eq_C_of_natDegree_eq_zero h,eval_C] at hx
      exact hH ((eq_C_of_natDegree_eq_zero h).trans (by rw [hx,C_0]))
    have hdH : derivative H ≠ 0 := fun e => h1 (natDegree_eq_zero_of_derivative_eq_zero e)
    have := (rootMultiplicity_pos hdH).mpr (show (derivative H).IsRoot x from he')
    rw [horder x hj] at hv
    omega
  · apply (IsAlgClosed.splits _).dvd_of_roots_le_roots hJ
    apply Multiset.le_iff_count.mpr
    intro x
    rw [roots_pow,Multiset.count_nsmul,count_roots,count_roots]
    by_cases hx : (D.comp F).IsRoot x
    · rw [deriv_order hfp hd hs hx,horder x hx,mul_one]
      have h := (Multiset.count_le_card x (derivative F).roots).trans
        (card_roots' (derivative F))
      rw [count_roots,deg_deriv hfp] at h
      omega
    · rw [rootMultiplicity_eq_zero hx]
      omega

theorem pullback_rat {f D : ℤ[X]} (hf : 2 ≤ f.natDegree)
    (hd : 0 < D.natDegree) (hs : (ratPoly D).Separable) (hr : CriticalRoots f D) :
    ∃ H : ℚ[X], ratPoly (D.comp f) = ratPoly (derivative f) * H ∧
      H.Separable ∧ ratPoly (D.comp f) ∣ H^f.natDegree := by
  have h := pullback_complex (F := cx (ratPoly f)) (D := cx (ratPoly D))
    (by simpa using hf) (by simpa using hd) hs.map (by
      intro x hx
      rw [IsRoot.def,eval_comp]
      exact (hr _).mpr ⟨x,hx,rfl⟩)
  have e : cx (ratPoly (D.comp f)) = (cx (ratPoly D)).comp (cx (ratPoly f)) := by
    rw [cx,ratPoly,map_comp,map_comp]
    rfl
  have e' : cx (ratPoly (derivative f)) = derivative (cx (ratPoly f)) := by
    rw [cx,ratPoly,cx,ratPoly,derivative_map,derivative_map]
  rw [← e,← e',deg_cx,deg_rat] at h
  obtain ⟨H,he⟩ := (Polynomial.map_dvd_map' (algebraMap ℚ ℂ)).mp h.1
  have hb := h.2 (cx H) (by rw [he,cx,Polynomial.map_mul]; rfl)
  refine ⟨H,he,(separable_map _).mp hb.1,(Polynomial.map_dvd_map' (algebraMap ℚ ℂ)).mp ?_⟩
  rw [Polynomial.map_pow]
  exact hb.2

theorem ratPoly_injective : Function.Injective ratPoly :=
  Polynomial.map_injective _ (Int.cast_injective (α := ℚ))

theorem integral_divisor {f g : ℤ[X]} (h : ratPoly f ∣ ratPoly g) :
    ∃ c : ℤ, c ≠ 0 ∧ f ∣ C c * g := by
  obtain ⟨h,he⟩ := h
  obtain ⟨w,c,hc,hw⟩ := clear_den h
  refine ⟨c,hc,w,ratPoly_injective ?_⟩
  have he' : ratPoly (C c * g) = C (c : ℚ) * ratPoly g := by simp [ratPoly]
  rw [he',he,show ratPoly (f*w) = ratPoly f * ratPoly w from Polynomial.map_mul (algebraMap ℤ ℚ),hw]
  ring

theorem resultant_integral_ne (D : ℤ[X]) (hd : 0 < D.natDegree)
    (hs : (ratPoly D).Separable) : D.resultant (derivative D) ≠ 0 := by
  intro h
  have he := congrArg (algebraMap ℤ ℚ) h
  rw [map_resultant,map_zero] at he
  apply resultant_ne hd (deg_rat D) (deg_rat (derivative D)).le _ he
  rw [ratPoly,ratPoly,← derivative_map]
  exact hs

/-- Data of Lemma 1. Separability is over the rational field. -/
structure CriticalData (f : ℤ[X]) where
  D : ℤ[X]
  prim : D.IsPrimitive
  degree : 0 < D.natDegree
  sep : (ratPoly D).Separable
  roots : CriticalRoots f D
  res : D.resultant (derivative D) ≠ 0
  J₀ : ℤ[X]
  simpRoots : (ratPoly J₀).Separable
  c : ℤ
  nz : c ≠ 0
  eq : C c * D.comp f = derivative f * J₀
  b : ℤ
  bnz : b ≠ 0
  div : D.comp f ∣ C b * J₀ ^ f.natDegree

theorem critical_values (f : ℤ[X]) (hf : 2 ≤ f.natDegree) :
    Nonempty (CriticalData f) := by
  obtain ⟨D,hp,hd,hs,hr⟩ := critical_poly f hf
  obtain ⟨H,he,hH,hdiv⟩ := pullback_rat hf hd hs hr
  obtain ⟨J,c,hc,hj⟩ := clear_den H
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hj' : (ratPoly J).Separable := by
    rw [hj,mul_comm]
    exact hH.mul_unit ((isUnit_iff_ne_zero.mpr hc').map C)
  have h0 : ratPoly (D.comp f) ∣ ratPoly (J ^ f.natDegree) := by
    rw [ratPoly,ratPoly,Polynomial.map_pow]
    change ratPoly (D.comp f) ∣ ratPoly J ^ f.natDegree
    rw [hj,mul_pow]
    exact dvd_mul_of_dvd_right hdiv _
  obtain ⟨b,hb,hb'⟩ := integral_divisor h0
  refine ⟨⟨D,hp,hd,hs,hr,resultant_integral_ne D hd hs,J,hj',c,hc,?_,b,hb,hb'⟩⟩
  apply ratPoly_injective
  have hmap (p q : ℤ[X]) : ratPoly (p*q) = ratPoly p * ratPoly q := Polynomial.map_mul _
  rw [hmap,hmap,he,hj,show ratPoly (C c) = C (c : ℚ) by simp [ratPoly]]
  ring

end PolySieve

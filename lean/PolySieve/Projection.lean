import PolySieve.Rigidity
import ModularBoxes.Grid

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve

variable {P : Bi ℂ} {k d m : ℕ} {R M : ℝ}

theorem piece_projection (hk : 1 ≤ k) (hm : 1 ≤ m) (hw : Weight P k d)
    (ht : bcoeff P d 0 ≠ 0) (hR : 1 ≤ R) {s : Points} (hp : CurvePiece P m M s)
    (hs : ∀ z ∈ s, (z.2.natAbs : ℝ) ≤ R^k) :
    ((s.image Prod.fst).card : ℝ) ≤ m * (5*R) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1 : ℝ) ≤ m * (5*R) := one_le_mul_of_one_le_of_one_le hm' (by linarith)
  rcases hp with h | ⟨L,T,I,_,hT,_,_,_,hbir,rfl⟩
  · exact le_trans (by exact_mod_cast Finset.card_image_le.trans_eq h) h1
  by_cases hL : L.natDegree = 0
  · apply le_trans _ h1
    have ha : ((I.image (param L T)).image Prod.fst).card ≤ 1 := by
      rw [Finset.image_image]
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      change L.eval i = L.eval j
      rw [eq_C_of_natDegree_eq_zero hL,eval_C,eval_C]
    exact_mod_cast ha
  obtain ⟨he,hn⟩ := weight_rigidity hw hk ht (Nat.pos_of_ne_zero hL) hbir.1
  have hle := (Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hL)).trans he
  have hc : (1 : ℝ) ≤ T.leadingCoeff.natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hn)
  rw [Finset.image_image]
  refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
  refine (arch_bound T (hk.trans hle) I hR ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) (by linarith))
  intro w hw'
  have hv : ((T.eval w).natAbs : ℝ) ≤ R^k :=
    hs (param L T w) (Finset.mem_image_of_mem _ hw')
  exact (hv.trans (pow_le_pow_right₀ hR hle)).trans
    (le_mul_of_one_le_left (by have : 0 < R := (by linarith); positivity) hc)

theorem projected_count (W : CurveIntegralParametrisation)
    (hk : 1 ≤ k) (hm : 1 ≤ m) {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X₀ R : ℝ), 2 ≤ X₀ → 1 ≤ R →
      ∀ (d : ℕ) (P : Bi ℂ), d ≤ m → Weight P k d → bcoeff P d 0 ≠ 0 →
      ∀ s : Points, (∀ z ∈ s, InRange (X₀^B) (X₀^B) z ∧ Incident P z ∧
        (z.2.natAbs : ℝ) ≤ R^k) →
      ((s.image Prod.fst).card : ℝ) ≤ K * X₀^η * R := by
  obtain ⟨l,hl⟩ := W m hm B hB
  obtain ⟨K,hK,hpart⟩ := hl η hη
  refine ⟨K*m*5,by positivity,?_⟩
  intro X₀ R hx hr d P hd hw ht s hs
  have hne : P ≠ 0 := by intro e; simp [e,bcoeff] at ht
  obtain ⟨parts,hp,hc,hb⟩ := hpart X₀ hx P hne ((hw.mono hd).total hk) s
    (fun z hz => ⟨(hs z hz).1,(hs z hz).2.1⟩)
  refine (cover_cost parts (fun u => u.image Prod.fst) (s.image Prod.fst)
    (m*(5*R)) ?_ ?_).trans ?_
  · intro q hq
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
    rw [← hp.2.2] at hz
    obtain ⟨u,hu,hzu⟩ := Finset.mem_biUnion.mp hz
    exact ⟨u,hu,Finset.mem_image_of_mem _ hzu⟩
  · intro u hu
    refine piece_projection hk hm hw ht hr (hb u hu) ?_
    intro z hz
    exact (hs z (by rw [← hp.2.2]; exact Finset.mem_biUnion.mpr ⟨u,hu,hz⟩)).2.2
  · exact (mul_le_mul_of_nonneg_right hc (by have : 0 < R := (by linarith); positivity :
      0 ≤ (m : ℝ)*(5*R))).trans_eq (by ring)

/-- Lemma 2 in the paper. Only the curve partition is a hypothesis. -/
theorem weighted_projection (W : CurveIntegralParametrisation)
    (hk : 1 ≤ k) (hd : 1 ≤ d) {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X₀ T : ℝ), 2 ≤ X₀ → 1 ≤ T → T ≤ X₀^B →
      ∀ P : Bi ℂ, Weight P k (k*d) → bcoeff P (k*d) 0 ≠ 0 →
      ∀ s : Points, (∀ z ∈ s, InRange (X₀^B) T z ∧ Incident P z) →
      ((s.image Prod.fst).card : ℝ) ≤ K * X₀^η * (1+T^(1/(k : ℝ))) ∧
      (Set.InjOn Prod.fst (↑s : Set Point) →
        (s.card : ℝ) ≤ K * X₀^η * (1+T^(1/(k : ℝ)))) := by
  obtain ⟨K,hK,h⟩ := projected_count W hk (Nat.mul_pos hk hd) hB hη
  refine ⟨K,hK,?_⟩
  intro X₀ T hx ht hu P hw he s hs
  have h0 : 0 < T := by linarith
  have hX : 0 < X₀ := by linarith
  have hh := h X₀ (T^(1/(k : ℝ))) hx (Real.one_le_rpow ht (by positivity))
    (k*d) P le_rfl hw he s (fun z hz => by
      obtain ⟨⟨ha,hb⟩,hi⟩ := hs z hz
      rw [one_div,Real.rpow_inv_natCast_pow h0.le (Nat.ne_of_gt hk)]
      exact ⟨⟨ha,hb.trans hu⟩,hi,hb⟩)
  have hb := hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (by positivity))
  refine ⟨hb,fun hinj => ?_⟩
  rwa [← Finset.card_image_of_injOn hinj]

end PolySieve

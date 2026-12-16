import PolySieve.Block

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open Filter RadicalSieve

/-- Counts hits in one dyadic input range. The index can carry extra marks. -/
def Dyadic (α : Type) (f : ℤ[X]) (δ K P : ℝ) : Prop :=
  ∀ N R θ : ℝ, P^(f.natDegree+1) ≤ N → 1 ≤ R → P^(2*f.natDegree) ≤ R^f.natDegree*N →
    ∀ (s : Finset α) (q a : α → ℤ), Set.InjOn q (↑s : Set α) →
    (∀ i ∈ s, P/2 < (q i : ℝ) ∧ (q i : ℝ) ≤ P ∧ 0 < f.eval (q i) ∧
      (f.eval (q i)).gcd (a i) = 1 ∧
      |(a i : ℝ)/(f.eval (q i) : ℤ) - θ| ≤ 1/N) → (s.card : ℝ) ≤ K*P^δ*R

theorem dyadic_bound (V : TwoDimVojtaReduction) (W : CurveIntegralParametrisation)
    (α : Type) {f : ℤ[X]} (hf : 2 ≤ f.natDegree) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ P in atTop, Dyadic α f δ K P := by
  let ξ := δ/5
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξ' : 2*ξ ≤ 1 := by unfold ξ; linarith
  obtain ⟨c⟩ := critical_values f hf
  obtain ⟨D,hd,hg⟩ := eventual_regular hf c
  let C₀ := 8*D^2
  have hc : 1 ≤ C₀ := by unfold C₀; nlinarith
  obtain ⟨K,hk,hb⟩ := eventual_box V W α hf c (heightExp_ge f c.D) hξ hξ
  let K₀ := 50*K*C₀
  have c0 := zero_lt_one.trans_le hc
  have d0 := zero_lt_one.trans_le hd
  have k0 : 0 < K₀ := by unfold K₀; positivity
  refine ⟨K₀+f.natDegree,by positivity,?_⟩
  filter_upwards [hg,hb,eventually_ge_atTop 1,eventually_ge_atTop (6*C₀^2),
    eventually_ge_atTop (magnitude c.D),
    (tendsto_rpow_atTop hξ).eventually_gt_atTop (D*c.loss*(1+3*C₀))]
    with P hreg hbox hp hh hm hs
  intro N R θ hn hr hn' s q a hqi hit
  have p0 := zero_lt_one.trans_le hp
  have n1 : 1 ≤ N := (one_le_pow₀ hp).trans hn
  let z := fun i => (f.eval (q i),a i)
  have hz : ∀ i ∈ s, 0 < (z i).1 ∧ (z i).1.gcd (z i).2 = 1 ∧
      Plane.len θ N (z i) ≤ 2*(D*P^f.natDegree) := by
    intro i his
    obtain ⟨h,h',hpos,hgcd,ha⟩ := hit i his
    exact ⟨hpos,hgcd,reduced_length n1 hpos (hreg _ h h').1 ha⟩
  rcases lattice_box n1 (by positivity) hz with ⟨b,he⟩|⟨A,B,I,J,x,y,hab,hi,hj,ha,hA,hB,he⟩
  · have h := repeated_value (f := f) (by omega) hqi he
    have h' : (s.card : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast h
    exact h'.trans ((le_add_of_nonneg_left k0.le).trans ((le_mul_of_one_le_right
      (by positivity) (Real.one_le_rpow hp hδ.le)).trans (le_mul_of_one_le_right
        (by positivity) hr)))
  have hle : 2*(2*(D*P^f.natDegree)) ≤ C₀*P^f.natDegree := by
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold C₀; nlinarith) (by positivity)
  obtain ⟨ha1,ha2⟩ := scale_area hf hp hn hn' ha hi hj
  have h := block_count hf hp hξ hξ' hd hc hk hr hh hm hs hreg hbox hi hj ha1 ha2 hab
    (hA.trans hle) (hB.trans hle) x y hqi (fun i his =>
      ⟨(hit i his).1,(hit i his).2.1,he i his⟩)
  have heq : P^δ = (P^ξ)^5 := by
    rw [← Real.rpow_mul_natCast p0.le,show ξ*(↑(5:ℕ):ℝ) = δ by unfold ξ; push_cast; ring]
  rw [heq]
  refine h.trans (le_trans (b := K₀*(P^ξ)^5*R) ?_ ?_)
  · unfold K₀; exact le_of_eq (by ring)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)) (zero_le_one.trans hr)

end PolySieve

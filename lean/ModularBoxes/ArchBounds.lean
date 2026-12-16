import ModularBoxes.RootDistance
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

/-- A cover of a finite set by fibres, with a real-valued cardinal bound. -/
theorem real_cover {α β : Type} [DecidableEq α] (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [∀ y, DecidablePred (fun x => P x y)]
    (C : ℝ) (h : ∀ x ∈ s, ∃ y ∈ t, P x y)
    (hb : ∀ y ∈ t, ((s.filter (fun x => P x y)).card : ℝ) ≤ C) :
    (s.card : ℝ) ≤ t.card * C := by
  have hs : s ⊆ t.biUnion (fun y => s.filter (fun x => P x y)) := by
    intro x hx
    obtain ⟨y,hy,he⟩ := h x hx
    exact Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_filter.mpr ⟨hx,he⟩⟩
  refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card hs).trans Finset.card_biUnion_le)) ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum hb

theorem int_disk (s : Finset ℤ) (z : ℂ) {R : ℝ} (hy : 1 ≤ R)
    (h : ∀ x ∈ s, ‖(x : ℂ)-z‖ < 2*R) : (s.card : ℝ) ≤ 5*R := by
  rcases s.eq_empty_or_nonempty with h0|hs
  · rw [h0,Finset.card_empty,Nat.cast_zero]
    linarith
  let a := s.min' hs
  let b := s.max' hs
  have hab : a ≤ b := s.min'_le_max' hs
  have hh : s ⊆ Finset.Icc a b := fun x hx =>
    Finset.mem_Icc.mpr ⟨s.min'_le _ hx,s.le_max' _ hx⟩
  have hc := (Finset.card_le_card hh)
  rw [Int.card_Icc] at hc
  have hi : (s.card : ℤ) ≤ b+1-a := by omega
  have hr : (s.card : ℝ) ≤ b+1-(a : ℝ) := by exact_mod_cast hi
  have ht := (norm_sub_le ((b : ℂ)-z) ((a : ℂ)-z)).trans_lt
    (add_lt_add (h b (s.max'_mem hs)) (h a (s.min'_mem hs)))
  rw [sub_sub_sub_cancel_right,← Int.cast_sub,Complex.norm_intCast,Int.cast_sub] at ht
  linarith [le_abs_self ((b : ℝ)-a)]

theorem arch_bound (g : ℤ[X]) (hg : 0 < g.natDegree) (s : Finset ℤ)
    {R : ℝ} (hr : 1 ≤ R)
    (he : ∀ x ∈ s, (↑(g.eval x).natAbs : ℝ) ≤ g.leadingCoeff.natAbs * R^g.natDegree) :
    (s.card : ℝ) ≤ g.natDegree * (5*R) := by
  classical
  have hn : g ≠ 0 := fun h => by simp [h] at hg
  have ha := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hn)
  have hp : 0 < R := by linarith
  refine (real_cover s (overField ℂ g).roots.toFinset
    (fun x z => ‖(x : ℂ)-z‖ < 2*R) (5*R) ?_ ?_).trans ?_
  · intro x hx
    simp only [Multiset.mem_toFinset]
    apply near_root g (IsAlgClosed.splits _) _ (by positivity)
    rw [Complex.norm_intCast,Complex.norm_intCast,← Int.cast_abs,← Int.cast_abs,
      ← Int.natCast_natAbs,← Int.natCast_natAbs,Int.cast_natCast,Int.cast_natCast]
    exact (he x hx).trans_lt (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (by linarith) hp.le hg.ne') (by positivity))
  · intro z _
    exact int_disk _ z hr fun _ hx => (Finset.mem_filter.mp hx).2
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((overField ℂ g).roots.toFinset_card_le.trans (roots_over_le ℂ g))) (by positivity)

end ModularBoxes

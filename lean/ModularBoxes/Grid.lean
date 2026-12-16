import ModularBoxes.Definitions

noncomputable section
open Polynomial
open scoped Polynomial.Bivariate BigOperators

namespace ModularBoxes

theorem cover_cost {ι α : Type} [DecidableEq α] (I : Finset ι) (T : ι → Finset α)
    (s : Finset α) (C : ℝ) (h : ∀ z ∈ s, ∃ i ∈ I, z ∈ T i)
    (hc : ∀ i ∈ I, ((T i).card : ℝ) ≤ C) : (s.card : ℝ) ≤ I.card * C := by
  have hsub : s ⊆ I.biUnion T := fun z hz => Finset.mem_biUnion.mpr (h z hz)
  have ht := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine le_trans (Nat.cast_le.mpr ht) ?_
  rw [Nat.cast_sum]
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul I
    (fun i => ((T i).card : ℝ)) C hc

end ModularBoxes

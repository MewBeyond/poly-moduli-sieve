import Radical.Base

/-! Arc covering and an exact disjoint grid of sampling cells. -/
namespace RadicalSieve

noncomputable section

def OnArc (a L w : ℝ) : Prop := w ∈ Set.Icc a (a + L)

def grid (N i : ℕ) : ℝ := (i : ℝ) / N

def cell (N i : ℕ) : Set ℝ := Set.Ioc (grid N i) (grid N (i+1))

lemma grid_step (N i : ℕ) : grid N (i+1) = grid N i + 1 / (N : ℝ) := by
  simp [grid, add_div]

lemma grid_mono (N i : ℕ) : grid N i ≤ grid N (i+1) := by
  rw [grid_step]
  exact le_add_of_nonneg_right (by positivity)

lemma cell_arc {N i : ℕ} {w : ℝ} (hw : w ∈ cell N i) :
    OnArc (grid N i) (1 / (N : ℝ)) w := by
  rw [OnArc, ← grid_step]
  exact ⟨hw.1.le, hw.2⟩

lemma cover_cells {N : ℕ} (hn : 0 < N) {w : ℝ} (hw : w ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ i ∈ Finset.range N, w ∈ cell N i := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hn
  let j := ⌈w * N⌉₊
  have hp : 0 < j := Nat.ceil_pos.mpr (mul_pos hw.1 n0)
  have hj : j ≤ N := Nat.ceil_le.mpr (mul_le_of_le_one_left n0.le hw.2)
  refine ⟨j-1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
  · exact (div_lt_iff₀ n0).mpr (Nat.lt_ceil.mp (show j - 1 < j by omega))
  · rw [grid, Nat.sub_add_cancel hp]
    exact (le_div_iff₀ n0).mpr (Nat.le_ceil _)

lemma unique_cell {N i j : ℕ} (hn : 0 < N) {w : ℝ}
    (hi : w ∈ cell N i) (hj : w ∈ cell N j) : i = j := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hn
  have a : (i : ℝ) < ↑(j+1) := (div_lt_div_iff_of_pos_right n0).mp (hi.1.trans_le hj.2)
  have b : (j : ℝ) < ↑(i+1) := (div_lt_div_iff_of_pos_right n0).mp (hj.1.trans_le hi.2)
  have : i < j+1 := by exact_mod_cast a
  have : j < i+1 := by exact_mod_cast b
  omega

end
end RadicalSieve

import Radical.Sampling

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open RadicalSieve
open scoped Real

def reduced (b : ℕ) : Finset ℕ := (Finset.Icc 1 b).filter fun a => a.Coprime b

def modulusSum (M : ℤ) (N : ℕ) (z : ℤ → ℂ) (b : ℕ) : ℝ :=
  ∑ a ∈ reduced b, ‖signal M N z ((a : ℝ) / b)‖ ^ 2

theorem modulus_nonneg (M : ℤ) (N : ℕ) (z : ℤ → ℂ) (b : ℕ) :
    0 ≤ modulusSum M N z b := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem index_shift {A : Type} [AddCommMonoid A] (M : ℤ) (N : ℕ) (f : ℤ → A) :
    (∑ j ∈ Finset.range N, f (M + (j+1 : ℕ))) =
      ∑ n ∈ Finset.Icc (M+1) (M+N), f n := by
  apply Finset.sum_bij (fun j _ => M + (j+1 : ℕ))
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i _ j _ e
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact ⟨(n-M-1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    rfl

theorem signal_interval (M : ℤ) (N : ℕ) (z : ℤ → ℂ) (w : ℝ) :
    signal M N z w = ∑ n ∈ Finset.Icc (M+1) (M+N),
      z n * Complex.exp (2 * π * Complex.I * ((n : ℝ) * w : ℝ)) :=
  index_shift M N (fun n => z n * Complex.exp (2 * π * Complex.I * ((n : ℝ) * w : ℝ)))

theorem energy_interval (M : ℤ) (N : ℕ) (z : ℤ → ℂ) :
    energy M N z = ∑ n ∈ Finset.Icc (M+1) (M+N), ‖z n‖ ^ 2 :=
  index_shift M N (fun n => ‖z n‖ ^ 2)

theorem modulus_exact (M : ℤ) (N : ℕ) (z : ℤ → ℂ) (b : ℕ) :
    modulusSum M N z b =
      ∑ a ∈ (Finset.Icc 1 b).filter (fun a => a.Coprime b),
      ‖∑ n ∈ Finset.Icc (M+1) (M+N),
        z n * phase ((n:ℝ) * ((a:ℝ)/b))‖ ^ 2 := by
  unfold modulusSum reduced
  simp_rw [signal_interval]
  rfl

variable {ι : Type} {N : ℕ}

abbrev Node (ι : Type) := Σ _ : ι, ℕ

def nodes (S : Finset ι) (b : ι → ℕ) : Finset (Node ι) := S.sigma fun i => reduced (b i)

def position (b : ι → ℕ) (w : Node ι) : ℝ := (w.2 : ℝ) / b w.1

def familySum (S : Finset ι) (b : ι → ℕ) (M : ℤ) (N : ℕ) (z : ℤ → ℂ) : ℝ :=
  ∑ i ∈ S, modulusSum M N z (b i)

def ratios (S : Finset ι) (b : ι → ℕ) (N : ℕ) : Set ℝ :=
  {v | ∃ (M : ℤ) (z : ℤ → ℂ), 0 < energy M N z ∧ v = familySum S b M N z / energy M N z}

def best (S : Finset ι) (b : ι → ℕ) (N : ℕ) : ℝ := sSup (ratios S b N)

theorem nodes_sum (S : Finset ι) (b : ι → ℕ) (M : ℤ) (z : ℤ → ℂ) :
    familySum S b M N z = ∑ w ∈ nodes S b, ‖signal M N z (position b w)‖ ^ 2 := by
  rw [nodes,Finset.sum_sigma]; rfl

theorem node_unit (S : Finset ι) (b : ι → ℕ) (w : Node ι) (hw : w ∈ nodes S b) :
    position b w ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨ha,ha'⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hw).2).1
  have h : (0 : ℝ) < w.2 := by exact_mod_cast ha
  have h' : (w.2 : ℝ) ≤ b w.1 := by exact_mod_cast ha'
  exact ⟨div_pos h (h.trans_le h'),div_le_one_of_le₀ h' (h.trans_le h').le⟩

theorem sample {S : Finset ι} {b : ι → ℕ} (hn : 0 < N)
    {L : ℝ} (hl : 0 ≤ L)
    (hcount : ∀ a : ℝ, ∀ t ⊆ nodes S b,
      (∀ i ∈ t, OnArc a (1/(N : ℝ)) (position b i)) → (t.card : ℝ) ≤ L)
    (M : ℤ) (z : ℤ → ℂ) :
    familySum S b M N z ≤ (1+4*π)*N*L*energy M N z := by
  rw [nodes_sum]
  exact gallagher_sampling hn _ _ (node_unit S b) hl hcount M z

theorem ratios_nonempty (S : Finset ι) (b : ι → ℕ) (hn : 0 < N) :
    (ratios S b N).Nonempty := by
  refine ⟨_,0,fun _ => 1,?_,rfl⟩
  simpa [energy,mass,RadicalSieve.coeff] using hn

theorem ratios_bdd (S : Finset ι) (b : ι → ℕ) (hn : 0 < N) :
    BddAbove (ratios S b N) := by
  refine ⟨(1+4*π)*N*(nodes S b).card,?_⟩
  rintro _ ⟨M,z,he,rfl⟩
  refine (div_le_iff₀ he).mpr (sample hn (Nat.cast_nonneg _) ?_ M z)
  intro a t ht _
  exact_mod_cast Finset.card_le_card ht

theorem best_le {S : Finset ι} {b : ι → ℕ} {U : ℝ} (hn : 0 < N)
    (h : ∀ M z, familySum S b M N z ≤ U*energy M N z) : best S b N ≤ U := by
  apply csSup_le (ratios_nonempty S b hn)
  rintro _ ⟨M,z,he,rfl⟩
  exact (div_le_iff₀ he).mpr (h M z)

theorem family_le (S : Finset ι) (b : ι → ℕ) (M : ℤ) (z : ℤ → ℂ) (hn : 0 < N) :
    familySum S b M N z ≤ best S b N*energy M N z := by
  by_cases he : 0 < energy M N z
  · exact (div_le_iff₀ he).mp (le_csSup (ratios_bdd S b hn) ⟨M,z,he,rfl⟩)
  have he' : energy M N z = 0 := le_antisymm (le_of_not_gt he)
    (by unfold energy mass; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h := sample (S := S) (b := b) hn (Nat.cast_nonneg (nodes S b).card)
    (fun _ t ht _ => by exact_mod_cast Finset.card_le_card ht) M z
  simpa only [he',mul_zero] using h

theorem best_ge {S : Finset ι} {b : ι → ℕ} {L : ℝ} (hn : 0 < N)
    {M : ℤ} {z : ℤ → ℂ} (he : 0 < energy M N z)
    (h : L*energy M N z ≤ familySum S b M N z) : L ≤ best S b N :=
  ((le_div_iff₀ he).mpr h).trans (le_csSup (ratios_bdd S b hn) ⟨M,z,he,rfl⟩)

theorem energy_nonneg (M : ℤ) (N : ℕ) (z : ℤ → ℂ) : 0 ≤ energy M N z :=
  by unfold energy mass; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end PolySieve

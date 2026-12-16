import PolySieve.Inputs

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open RadicalSieve

def pad (M : ℤ) (N : ℕ) (z : ℤ → ℂ) : ℤ → ℂ :=
  fun n => if n ≤ M+N then z n else 0

variable {N T : ℕ}

theorem pad_sum {A : Type} [AddCommMonoid A] (h : N ≤ T) (M : ℤ) (z : ℤ → ℂ)
    (F : ℤ → ℂ → A) (hf : ∀ j, F j 0 = 0) :
    (∑ j ∈ Finset.Icc (M+1) (M+T), F j (pad M N z j)) =
    ∑ j ∈ Finset.Icc (M+1) (M+N), F j (z j) := by
  have hs : Finset.Icc (M+1) (M+N) ⊆ Finset.Icc (M+1) (M+T) := by
    intro n hn
    rw [Finset.mem_Icc] at *
    omega
  rw [← Finset.sum_subset hs]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [pad,if_pos (Finset.mem_Icc.mp hn).2]
  · intro n hn hn'
    have h' : ¬ n ≤ M+N := fun he => hn' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,he⟩)
    rw [pad,if_neg h',hf]

theorem pad_energy (h : N ≤ T) (M : ℤ) (z : ℤ → ℂ) :
    energy M T (pad M N z) = energy M N z := by
  rw [energy_interval,energy_interval]
  exact pad_sum h M z (fun _ u => ‖u‖^2) (by simp)

theorem pad_signal (h : N ≤ T) (M : ℤ) (z : ℤ → ℂ) (w : ℝ) :
    signal M T (pad M N z) w = signal M N z w := by
  rw [signal_interval,signal_interval]
  exact pad_sum h M z (fun n u => u * phase ((n:ℝ)*w)) (by simp)

theorem best_mono {ι : Type} (S : Finset ι) (b : ι → ℕ) (hn : 0 < N) (h : N ≤ T) :
    best S b N ≤ best S b T := by
  apply best_le hn
  intro M z
  have ha := family_le S b M (pad M N z) (hn.trans_le h)
  rw [pad_energy h,nodes_sum] at ha
  rw [nodes_sum]
  simp_rw [pad_signal h] at ha
  exact ha

end PolySieve

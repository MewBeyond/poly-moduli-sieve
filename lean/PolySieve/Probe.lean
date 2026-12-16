import PolySieve.Sieve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open RadicalSieve
open scoped Real

def probe (θ : ℝ) (n : ℤ) := tone (-n) θ

variable {x θ : ℝ} {N : ℕ}

theorem probe_energy (θ : ℝ) (N : ℕ) : energy 0 N (probe θ) = N := by
  simp [energy,mass,RadicalSieve.coeff,probe,tone_unit]

theorem probe_signal (x θ : ℝ) (N : ℕ) :
    signal 0 N (probe θ) x =
      ∑ j ∈ Finset.range N, Complex.exp (((2*π*(j+1 : ℝ)*(x-θ) : ℝ) : ℂ) * Complex.I) := by
  unfold signal
  apply Finset.sum_congr rfl
  intro j _
  rw [zero_add,probe,← tone_phase,tone,tone,← Complex.exp_add]
  congr 1
  unfold freq
  push_cast
  ring

theorem probe_at (θ : ℝ) (N : ℕ) : ‖signal 0 N (probe θ) θ‖ = N := by
  simp [probe_signal]

theorem probe_near (hn : 0 < N) (h : |x-θ| ≤ 1/(8*(N:ℝ))) :
    (N:ℝ)/2 ≤ ‖signal 0 N (probe θ) x‖ := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hπ := Real.pi_pos
  rw [probe_signal]
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  calc
    _ = ∑ _j ∈ Finset.range N, (1/2:ℝ) := by simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : (j:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hj
      rw [Complex.exp_ofReal_mul_I_re,← Real.cos_abs,← Real.cos_pi_div_three]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π*((j:ℝ)+1))]
      calc
        _ ≤ 2*π*N*(1/(8*(N:ℝ))) := by gcongr
        _ = π/4 := by field_simp; ring
        _ ≤ _ := by linarith

variable {ι : Type} {S U : Finset ι} {b : ι → ℕ}

theorem reduced_one {m : ℕ} (h : 0 < m) : 1 ∈ reduced m :=
  Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,h⟩,Nat.coprime_one_left _⟩

theorem single_frequency (hn : 0 < N) {i : ι} (hi : i ∈ S) (hb : 0 < b i) :
    (N : ℝ) ≤ best S b N := by
  let θ := (1 : ℝ)/b i
  apply best_ge hn (M := 0) (z := probe θ)
    (by rw [probe_energy]; exact_mod_cast hn)
  rw [probe_energy]
  unfold familySum
  apply le_trans _ (Finset.single_le_sum (f := fun j => modulusSum 0 N (probe θ) (b j))
    (fun _ _ => modulus_nonneg ..) hi)
  unfold modulusSum
  apply le_trans _ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (reduced_one hb))
  rw [Nat.cast_one,probe_at,sq]

theorem cluster_gain (hn : 0 < N) (hu : U ⊆ S)
    (hw : ∀ i ∈ U, ∃ a ∈ reduced (b i), |(a:ℝ)/b i-θ| ≤ 1/(8*(N:ℝ))) :
    (N : ℝ)*U.card/4 ≤ best S b N := by
  apply best_ge hn (M := 0) (z := probe θ)
    (by rw [probe_energy]; exact_mod_cast hn)
  rw [probe_energy,familySum]
  calc
    _ = ∑ _i ∈ U, ((N:ℝ)/2)^2 := by simp; ring
    _ ≤ ∑ i ∈ U, modulusSum 0 N (probe θ) (b i) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨a,ha,he⟩ := hw i hi
      exact (pow_le_pow_left₀ (by positivity) (probe_near hn he) 2).trans
        (Finset.single_le_sum (f := fun a' : ℕ => ‖signal 0 N (probe θ) ((a':ℝ)/b i)‖^2)
          (fun _ _ => sq_nonneg _) ha)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => modulus_nonneg ..)

end PolySieve

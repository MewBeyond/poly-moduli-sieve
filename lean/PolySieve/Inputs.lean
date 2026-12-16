import PolySieve.Sieve

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open RadicalSieve

def inputs (f : ℤ[X]) (Q : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Q⌋₊).filter fun q => 1 ≤ f.eval (q : ℤ)

def modulus (f : ℤ[X]) (q : ℕ) : ℕ := (f.eval (q : ℤ)).toNat

def polySum (f : ℤ[X]) (Q : ℝ) := familySum (inputs f Q) (modulus f)

/-- Definition (1), including the shift and every repeated polynomial value. -/
def delta (f : ℤ[X]) (Q : ℝ) := best (inputs f Q) (modulus f)

theorem polynomial_exact (f : ℤ[X]) (Q : ℝ) (M : ℤ) (N : ℕ) (z : ℤ → ℂ) :
    polySum f Q M N z =
      ∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => 1 ≤ f.eval (q : ℤ)),
        modulusSum M N z (f.eval (q : ℤ)).toNat := rfl

variable {f : ℤ[X]} {P Q : ℝ} {q : ℕ}

theorem mem_inputs (hq : 0 ≤ Q) : q ∈ inputs f Q ↔
    1 ≤ q ∧ (q : ℝ) ≤ Q ∧ 0 < f.eval (q : ℤ) := by
  rw [inputs,Finset.mem_filter,Finset.mem_Icc,Nat.le_floor_iff hq,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => by omega

theorem modulus_eq (hq : 0 < f.eval (q : ℤ)) :
    (modulus f q : ℤ) = f.eval (q : ℤ) := Int.toNat_of_nonneg hq.le

theorem modulus_pos (hq : 0 < f.eval (q : ℤ)) : 0 < modulus f q :=
  by unfold modulus; omega

theorem modulus_val (hq : 0 < f.eval (q : ℤ)) :
    (modulus f q : ℝ) = ((f.eval (q : ℤ) : ℤ) : ℝ) := by
  rw [← modulus_eq hq,Int.cast_natCast]

theorem input_inclusion (hq : 0 ≤ Q) (hp : P ≤ Q) :
    nodes (inputs f P) (modulus f) ⊆ nodes (inputs f Q) (modulus f) := by
  intro i hi
  obtain ⟨h,h'⟩ := Finset.mem_sigma.mp hi
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp ha
  exact Finset.mem_sigma.mpr ⟨(mem_inputs hq).mpr ⟨h1,
    (Nat.le_floor_iff hq).mp (h2.trans (Nat.floor_mono hp)),by omega⟩,h'⟩

theorem unique_in_arc {b a a' : ℕ} {N θ : ℝ} (hb : 0 < b) (hn : (b : ℝ) < N)
    (ha : OnArc θ (1/N) ((a : ℝ)/b)) (ha' : OnArc θ (1/N) ((a' : ℝ)/b)) :
    a = a' := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hh : |((a : ℝ) - a')/b| ≤ 1/N := by
    rw [sub_div]
    exact abs_le.mpr ⟨by linarith [ha.1,ha'.2],by linarith [ha.2,ha'.1]⟩
  rw [abs_div,abs_of_pos b0] at hh
  by_contra e
  have h1 : 1 ≤ |(a : ℝ) - a'| := by
    simpa only [Int.cast_sub,Int.cast_natCast] using
      one_le_abs_int (show (a : ℤ)-a' ≠ 0 by omega)
  exact (not_le.mpr (one_div_lt_one_div_of_lt b0 hn))
    ((div_le_div_of_nonneg_right h1 b0.le).trans hh)

end PolySieve

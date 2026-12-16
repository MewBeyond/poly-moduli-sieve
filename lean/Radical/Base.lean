import ModularBoxes.Definitions
import Mathlib.Data.Int.GCD
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Rify
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push

namespace RadicalSieve

def ht (x y : ℤ) : ℝ := max |(x : ℝ)| |(y : ℝ)|

lemma ht_left (x y : ℤ) : |(x : ℝ)| ≤ ht x y := le_max_left _ _
lemma ht_right (x y : ℤ) : |(y : ℝ)| ≤ ht x y := le_max_right _ _
lemma ht_le {x y : ℤ} {P : ℝ} (hx : |(x : ℝ)| ≤ P) (hy : |(y : ℝ)| ≤ P) :
    ht x y ≤ P := max_le hx hy

lemma natAbs_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

lemma one_le_abs_int {x : ℤ} (hx : x ≠ 0) : 1 ≤ |(x : ℝ)| := by
  rw [← natAbs_real]
  exact_mod_cast (show 1 ≤ x.natAbs from Int.natAbs_pos.mpr hx)

lemma primitive_abs_eq {x y u v : ℤ} (hxy : x.gcd y = 1) (huv : u.gcd v = 1)
    (h : x * v = u * y) : x.natAbs = u.natAbs ∧ y.natAbs = v.natAbs := by
  have hx : x ∣ u := Int.dvd_of_dvd_mul_right_of_gcd_one
    (by rw [mul_comm y, ← h]; exact dvd_mul_right _ _) hxy
  have hu : u ∣ x := Int.dvd_of_dvd_mul_right_of_gcd_one
    (by rw [mul_comm v, h]; exact dvd_mul_right _ _) huv
  have hy : y ∣ v := Int.dvd_of_dvd_mul_right_of_gcd_one
    (by rw [h]; exact dvd_mul_left _ _) (by rw [Int.gcd_comm]; exact hxy)
  have hv : v ∣ y := Int.dvd_of_dvd_mul_right_of_gcd_one
    (by rw [← h]; exact dvd_mul_left _ _) (by rw [Int.gcd_comm]; exact huv)
  exact ⟨Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hx) (Int.natAbs_dvd_natAbs.mpr hu),
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hy) (Int.natAbs_dvd_natAbs.mpr hv)⟩

/-- A bounded integer box, used also for bounded families of lattice points. -/
noncomputable def box (B : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-⌈B⌉) ⌈B⌉ ×ˢ Finset.Icc (-⌈B⌉) ⌈B⌉

lemma mem_box {x y : ℤ} {B : ℝ} (hx : |(x : ℝ)| ≤ B) (hy : |(y : ℝ)| ≤ B) :
    (x,y) ∈ box B := by
  have bound (z : ℤ) (hz : |(z : ℝ)| ≤ B) : z ∈ Finset.Icc (-⌈B⌉) ⌈B⌉ := by
    rw [Finset.mem_Icc, ← abs_le]
    exact_mod_cast hz.trans (Int.le_ceil B)
  exact Finset.mem_product.mpr ⟨bound _ hx, bound _ hy⟩

end RadicalSieve

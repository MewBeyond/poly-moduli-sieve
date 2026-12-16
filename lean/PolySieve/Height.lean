import PolySieve.Form

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve

variable {P Q : Bi ℤ} {d : ℕ} {H K : ℝ}

theorem height_iff (P : Bi ℤ) (H : ℝ) :
    HeightLE P H ↔ ∀ i j, |((bcoeff P i j : ℤ) : ℝ)| ≤ H := by
  simp only [HeightLE,cast_abs]

theorem height_product (hd : DegreeLE (P*Q) d) (hh : 0 ≤ H) (hk : 0 ≤ K)
    (hp : HeightLE P H) (hq : HeightLE Q K) :
    HeightLE (P*Q) (((d : ℝ)+1)^2*H*K) := by
  rw [height_iff] at hp hq ⊢
  intro i j
  by_cases hij : d < i+j
  · rw [hd _ _ hij,Int.cast_zero,abs_zero]
    positivity
  rw [bcoeff_mul,Int.cast_sum]
  have hi : (i : ℝ) ≤ d := by exact_mod_cast (by omega : i ≤ d)
  have hj : (j : ℝ) ≤ d := by exact_mod_cast (by omega : j ≤ d)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine (Finset.sum_le_card_nsmul _ _ (((i : ℝ)+1)*(H*K)) ?_).trans ?_
  · intro y _
    rw [Int.cast_sum]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    refine (Finset.sum_le_card_nsmul _ _ (H*K) ?_).trans_eq ?_
    · intro x _
      rw [Int.cast_mul,abs_mul]
      exact mul_le_mul (hp ..) (hq ..) (abs_nonneg _) hh
    · simp [nsmul_eq_mul,Finset.Nat.card_antidiagonal]
  · rw [nsmul_eq_mul,Finset.Nat.card_antidiagonal,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ((d : ℝ)+1)*(((d : ℝ)+1)*(H*K)) := by gcongr
      _ = _ := by ring

theorem height_add (hp : HeightLE P H) (hq : HeightLE Q K) :
    HeightLE (P+Q) (H+K) := by
  rw [height_iff] at hp hq ⊢
  intro i j
  simp only [bcoeff,coeff_add,Int.cast_add]
  exact (abs_add_le ..).trans (add_le_add (hp i j) (hq i j))

theorem linear_height {A B c : ℤ} (ha : |(A : ℝ)| ≤ H)
    (hb : |(B : ℝ)| ≤ H) (hc : |(c : ℝ)| ≤ H) :
    HeightLE (linear A B c) (3*H) := by
  have h0 := (abs_nonneg _).trans ha
  rw [show 3*H = H+H+H by ring]
  refine height_add (height_add ?_ ?_) ?_ <;> rw [height_iff] <;>
    intro i j <;> simp only [bcoeff,CC,coeff_C,coeff_C_mul,coeff_X] <;>
    split_ifs <;> simp only [coeff_C,coeff_C_mul,coeff_X,coeff_zero,coeff_one]
  all_goals try split_ifs
  all_goals simp_all

def amp (d : ℕ) : ℝ := ((d : ℝ)+1)^2*3

theorem amp_one (d : ℕ) : 1 ≤ amp d := by
  unfold amp
  nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

theorem height_linear_pow {A B c : ℤ} (ha : |(A : ℝ)| ≤ H)
    (hb : |(B : ℝ)| ≤ H) (hc : |(c : ℝ)| ≤ H) (hH : 1 ≤ H)
    {i : ℕ} (hi : i ≤ d) : HeightLE (linear A B c ^ i) ((amp d*H)^i) := by
  have h0 := (abs_nonneg _).trans ha
  have h1 := one_le_mul_of_one_le_of_one_le (amp_one d) hH
  induction i with
  | zero =>
    rw [pow_zero,pow_zero,height_iff]
    intro i j
    simp only [bcoeff,coeff_one]
    split_ifs <;> simp [coeff_one]
    split <;> norm_num
  | succ i ih =>
    have hdeg : DegreeLE (linear A B c ^ i * linear A B c) d := by
      rw [← pow_succ,degree_weight]
      exact ((linear_weight A B c).pow (i+1)).mono (by omega)
    rw [pow_succ,pow_succ]
    have hh := height_product hdeg (pow_nonneg (zero_le_one.trans h1) i) (by positivity)
      (ih (by omega)) (linear_height ha hb hc)
    convert hh using 1
    unfold amp
    ring

def magnitude (D : ℤ[X]) : ℝ :=
  (1 + ∑ i ∈ Finset.range (D.natDegree+1), |(D.coeff i : ℝ)|) * (amp D.natDegree)^D.natDegree

theorem test_height (D : ℤ[X]) {A B c : ℤ} (ha : |(A : ℝ)| ≤ H)
    (hb : |(B : ℝ)| ≤ H) (hc : |(c : ℝ)| ≤ H) (hH : 1 ≤ H) :
    HeightLE (testPoly D A B c) (magnitude D * H^D.natDegree) := by
  have h1 := one_le_mul_of_one_le_of_one_le (amp_one D.natDegree) hH
  rw [height_iff,test_expansion]
  intro x y
  rw [bcoeff_sum, Int.cast_sum,magnitude,mul_assoc,← mul_pow]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (pow_nonneg (zero_le_one.trans h1) D.natDegree))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hh := (height_iff _ _).mp (height_linear_pow ha hb hc hH hi') x y
  simp only [bcoeff,CC,coeff_C_mul,Int.cast_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hh.trans (pow_le_pow_right₀ h1 hi')) (abs_nonneg _)

end PolySieve

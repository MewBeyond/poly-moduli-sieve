import PolySieve.Weight
import ModularBoxes.ArchBounds

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve

variable {L T : ℤ[X]} {P : Bi ℂ} {k d : ℕ}

theorem substitution_triangle (h : DegreeLE P d) (L T : ℤ[X]) :
    substitute L T P = ∑ j ∈ Finset.range (d+1), ∑ i ∈ Finset.range (d-j+1),
      C (bcoeff P i j) * (overField ℂ L)^i * (overField ℂ T)^j := by
  unfold substitute
  conv_lhs => rw [triangle h]
  simp [aevalAeval,CC,overField]

theorem mixed_degree_lt (h : Weight P k d) (hT : T.natDegree < k*L.natDegree)
    (i j : ℕ) (hj : j ≠ 0) :
    (C (bcoeff P i j) * (overField ℂ L)^i * (overField ℂ T)^j).coeff
        (d*L.natDegree) = 0 := by
  by_cases hi : d < i+k*j
  · simp [h i j hi]
  apply coeff_eq_zero_of_natDegree_lt
  apply natDegree_mul_le.trans_lt
  apply (Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans_lt
  rw [natDegree_pow,natDegree_pow,degree_over,degree_over]
  calc
    i*L.natDegree+j*T.natDegree < i*L.natDegree+j*(k*L.natDegree) :=
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hT (Nat.pos_of_ne_zero hj)) _
    _ = (i+k*j)*L.natDegree := by ring
    _ ≤ d*L.natDegree := Nat.mul_le_mul_right _ (le_of_not_gt hi)

/-- The coefficient which cannot be cancelled, even if T vanishes identically. -/
theorem top_after_substitution (h : Weight P k d) (hk : 1 ≤ k)
    (hL : 0 < L.natDegree) (hT : T.natDegree < k*L.natDegree) :
    (substitute L T P).coeff (d*L.natDegree) =
      bcoeff P d 0 * ((overField ℂ L).leadingCoeff)^d := by
  rw [substitution_triangle (h.total hk),finset_sum_coeff,Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_zero,finset_sum_coeff,Finset.sum_eq_single_of_mem d
      (Finset.mem_range.mpr (by omega))]
    · rw [pow_zero,mul_one,coeff_C_mul,← leadingCoeff_pow,leadingCoeff,natDegree_pow,degree_over]
    · intro i hi hne
      rw [pow_zero,mul_one,coeff_C_mul]
      rw [Finset.mem_range] at hi
      rw [coeff_eq_zero_of_natDegree_lt _,mul_zero]
      rw [natDegree_pow,degree_over]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hL
  · intro j _ hj
    rw [finset_sum_coeff]
    exact Finset.sum_eq_zero fun i _ => mixed_degree_lt h hT i j hj

theorem weight_rigidity (h : Weight P k d) (hk : 1 ≤ k) (ht : bcoeff P d 0 ≠ 0)
    (hL : 0 < L.natDegree) (h0 : substitute L T P = 0) :
    k*L.natDegree ≤ T.natDegree ∧ T ≠ 0 := by
  have hle : k*L.natDegree ≤ T.natDegree := by
    by_contra! hlt
    have he := top_after_substitution h hk hL hlt
    rw [h0,coeff_zero] at he
    have hn : (overField ℂ L).leadingCoeff ≠ 0 := by
      apply leadingCoeff_ne_zero.mpr
      intro hzero
      have := degree_over (K := ℂ) L
      rw [hzero,natDegree_zero] at this
      omega
    exact (mul_ne_zero ht (pow_ne_zero d hn)) he.symm
  refine ⟨hle,fun hzero => ?_⟩
  rw [hzero,natDegree_zero] at hle
  exact (Nat.mul_pos hk hL).not_ge hle

end PolySieve

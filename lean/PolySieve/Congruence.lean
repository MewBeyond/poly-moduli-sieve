import PolySieve.Probe
import Mathlib.Data.Int.ModEq

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


theorem positive_inverse {c d : ℤ} (hd : 1 < d) (hc : IsCoprime c d) :
    ∃ u : ℤ, 0 < u ∧ u < d ∧ 1 ≡ u*c [ZMOD d] := by
  obtain ⟨x,y,hxy⟩ := hc
  have h : 1 ≡ x*c [ZMOD d] := Int.modEq_iff_dvd.mpr ⟨-y,by linear_combination hxy⟩
  have e : x%d ≡ x [ZMOD d] := Int.emod_emod x d
  have hh := h.trans (e.mul_right c).symm
  refine ⟨x%d,?_,Int.emod_lt_of_pos _ (by omega),hh⟩
  have h0 := Int.emod_nonneg x (by omega : d ≠ 0)
  by_contra! h'
  have h1 := hh.symm.dvd
  rw [show x%d = 0 by omega,zero_mul,sub_zero] at h1
  exact hd.not_ge (Int.le_of_dvd zero_lt_one h1)

theorem reduced_from_congruence {b : ℕ} {d u : ℤ}
    (hb : 2 ≤ b) (hu : 0 < u) (hd : u ≤ d) (he : 1 ≡ u*(b:ℤ) [ZMOD d]) :
    ∃ a ∈ reduced b, u*(b:ℤ)-1 = d*(a:ℤ) := by
  have d0 := hu.trans_le hd
  obtain ⟨x,hx⟩ := he.dvd
  have hx0 : 0 < x := by
    apply pos_of_mul_pos_right _ d0.le
    rw [← hx]
    have ha := mul_le_mul_of_nonneg_right (show 1 ≤ u by omega)
      (Int.natCast_nonneg b)
    omega
  have hx1 : x ≤ b := by
    apply (mul_le_mul_iff_right₀ d0).mp
    rw [← hx]
    exact (sub_le_self _ zero_le_one).trans
      (mul_le_mul_of_nonneg_right hd (Int.natCast_nonneg _))
  have hc : IsCoprime (x.toNat : ℤ) (b : ℤ) := by
    refine ⟨-d,u,?_⟩
    rw [Int.toNat_of_nonneg hx0.le]
    linear_combination hx
  have h := Int.isCoprime_iff_gcd_eq_one.mp hc
  rw [Int.gcd_natCast_natCast] at h
  exact ⟨x.toNat,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h⟩,
    by rwa [Int.toNat_of_nonneg hx0.le]⟩

theorem rational_hit {b N : ℕ} {d u : ℤ} (hn : 0 < N)
    (hb : 2 ≤ b) (hu : 0 < u) (hd : u ≤ d) (he : 1 ≡ u*(b:ℤ) [ZMOD d])
    (hs : 16*(N:ℝ) ≤ (d:ℝ)*b) :
    ∃ a ∈ reduced b, |(a:ℝ)/b-(u:ℝ)/d| ≤ 1/(8*(N:ℝ)) := by
  obtain ⟨a,ha,heq⟩ := reduced_from_congruence hb hu hd he
  have h' : (u:ℝ)*b-1 = (d:ℝ)*a := by exact_mod_cast heq
  have b0 : 0 < b := by omega
  have d0 := hu.trans_le hd
  have h : (a:ℝ)/b-(u:ℝ)/d = -(1/((d:ℝ)*b)) := by
    field_simp
    linarith
  refine ⟨a,ha,?_⟩
  rw [h,abs_neg,abs_of_pos (by positivity : 0 < 1/((d:ℝ)*b))]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem affine_class {b d : ℤ} (hb : IsCoprime b d) (r : ℤ) :
    ∃ s : ℤ, ∀ q : ℤ, q ≡ s [ZMOD d] → d ∣ b*q+r := by
  obtain ⟨x,y,h⟩ := hb
  refine ⟨-(x*r),?_⟩
  intro q hq
  apply Int.modEq_zero_iff_dvd.mp
  refine ((hq.mul_left b).add_right r).trans (Int.modEq_zero_iff_dvd.mpr ?_)
  exact ⟨y*r,by linear_combination -r*h⟩

end PolySieve

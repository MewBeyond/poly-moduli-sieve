import Radical.Basis
import ModularBoxes.Interfaces

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve

open RadicalSieve RadicalSieve.Plane

variable {α : Type} {θ N R : ℝ}

theorem reduced_length {a b : ℤ} (hn : 1 ≤ N)
    (hb : 0 < b) (hr : (b : ℝ) ≤ R) (ha : |(a : ℝ)/b - θ| ≤ 1/N) :
    len θ N (b,a) ≤ 2 * R := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have h0 := b0.trans_le hr
  have n0 : 0 < N := by linarith
  have hy : |Plane.Y θ N (b,a)| ≤ R := by
    have he : Plane.Y θ N (b,a) = (b : ℝ) * (N * ((a : ℝ)/b-θ)) := by
      simp only [Plane.Y]
      field_simp
    rw [he,abs_mul,abs_mul,abs_of_pos b0,abs_of_pos n0]
    apply le_trans _ hr
    exact mul_le_of_le_one_right b0.le (by rw [mul_comm]; exact (le_div_iff₀ n0).mp ha)
  apply le_of_sq_le_sq _ (by positivity)
  rw [len_sq]
  simp only
  nlinarith only [sq_le_sq.mpr (hy.trans (le_abs_self _)),
    pow_le_pow_left₀ b0.le hr 2,sq_nonneg R]

theorem cramer (p q z : Plane.V) (hd : det p q = 1) :
    z.1 = p.1*det z q+q.1*det p z := by
  unfold det at *
  linear_combination -z.1 * hd

theorem det_le {p q : Plane.V} (hn : 0 < N) (hp : len θ N p ≤ R) :
    |(det p q : ℝ)| ≤ R*len θ N q/N := by
  have h := area_le θ N p q
  rw [abs_mul,abs_of_pos hn,mul_comm] at h
  exact (le_div_iff₀ hn).mpr (h.trans (mul_le_mul_of_nonneg_right hp (len_nonneg ..)))

/-- A repeated positive denominator, or unimodular coordinates of controlled area. -/
theorem lattice_box {s : Finset α} {z : α → Plane.V} (hn : 1 ≤ N) (hr : 0 < R)
    (hz : ∀ i ∈ s, 0 < (z i).1 ∧ (z i).1.gcd (z i).2 = 1 ∧ len θ N (z i) ≤ R) :
    (∃ b : ℤ, ∀ i ∈ s, (z i).1 = b) ∨
    ∃ (A B : ℤ) (I J : ℝ) (x y : α → ℤ), A.gcd B = 1 ∧ 1 ≤ I ∧ 1 ≤ J ∧
      I*J*N ≤ 2*R^2 ∧ |(A : ℝ)| ≤ 2*R ∧ |(B : ℝ)| ≤ 2*R ∧
      ∀ i ∈ s, (z i).1 = A*x i+B*y i ∧ |(x i : ℝ)| ≤ I ∧ |(y i : ℝ)| ≤ J := by
  obtain ⟨p,hp⟩ := shortest θ N hn
  have hpr := hp.primitive θ N hn
  have hp0 := zero_lt_one.trans_le (one_le_len θ N hn hp.1)
  obtain ⟨q₀,hq⟩ := bezout_vector hpr
  obtain ⟨q,hd,hred⟩ := reduce_second θ N hp0 q₀ hq
  obtain ⟨hle,_,_,hprod⟩ := reduced_area θ N hn hp hd hred
  have hn0 : 0 < N := by linarith
  by_cases h : ∀ i ∈ s, det p (z i) = 0
  · left
    refine ⟨↑p.1.natAbs,fun i hi => ?_⟩
    obtain ⟨hb,hi',_⟩ := hz i hi
    have he := (primitive_abs_eq hpr hi' (by
      rw [mul_comm (z i).1]; exact sub_eq_zero.mp (h i hi))).1
    rw [he,Int.natCast_natAbs,abs_of_pos hb]
  right
  push Not at h
  obtain ⟨i,hi,hne⟩ := h
  let I := R*len θ N q/N
  let J := R*len θ N p/N
  have h1 (j : α) (hj : j ∈ s) : |(det p (z j) : ℝ)| ≤ J := by
    have he : det p (z j) = -det (z j) p := by unfold det; ring
    rw [he,Int.cast_neg,abs_neg]
    exact det_le hn0 (hz _ hj).2.2
  have hj := (one_le_abs_int hne).trans (h1 i hi)
  have hi' : J ≤ I := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hr.le) hn0.le
  have hp' : N ≤ R*len θ N p := (one_le_div hn0).mp hj
  have hq' : len θ N q ≤ 2*R := by
    apply le_of_mul_le_mul_left _ hp0
    linarith only [hprod,hp',hn0]
  refine ⟨p.1,q.1,I,J,fun j => det (z j) q,fun j => det p (z j),gcd_of_basis hd,
    hj.trans hi',hj,?_,(fst_le ..).trans (hle.trans hq'),(fst_le ..).trans hq',
    fun j hj => ⟨cramer _ _ _ hd,det_le hn0 (hz _ hj).2.2,h1 _ hj⟩⟩
  have h2 : len θ N p*len θ N q ≤ 2*N := by linarith only [hprod,hn0]
  unfold I J
  field_simp
  linarith only [h2]

end PolySieve

import PolySieve.Tiles

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


variable {k : ℕ} {C₀ D P N I J R L S : ℝ}

theorem scale_area (hk : 2 ≤ k) (hp : 1 ≤ P)
    (hn : P^(k+1) ≤ N) (hr : P^(2*k) ≤ R^k*N)
    (ha : I*J*N ≤ 2*(2*(D*P^k))^2) (hi : 1 ≤ I) (hj : 1 ≤ J) :
    I*J ≤ 8*D^2*P^(k-1) ∧ I*J ≤ 8*D^2*R^k := by
  have p0 : 0 < P := zero_lt_one.trans_le hp
  have h : I*J*N ≤ 8*D^2*P^(2*k) := by
    rw [mul_comm 2 k,pow_mul]; exact ha.trans_eq (by ring)
  constructor
  · apply (mul_le_mul_iff_left₀ (pow_pos p0 (k+1))).mp
    rw [mul_assoc (8*D^2),← pow_add,show k-1+(k+1) = 2*k by omega]
    exact (mul_le_mul_of_nonneg_left hn (by
      exact zero_le_one.trans (one_le_mul_of_one_le_of_one_le hi hj))).trans h
  · apply (mul_le_mul_iff_left₀ ((pow_pos p0 (k+1)).trans_le hn)).mp
    rw [mul_assoc (8*D^2)]
    exact h.trans (mul_le_mul_of_nonneg_left hr (by positivity))

theorem small_side (hi : 1 ≤ I) (hj : 1 ≤ J) (hp : 1 ≤ P) (hc : 1 ≤ C₀)
    (hk : 2 ≤ k) (hl : 1 ≤ L) (ha : I*J ≤ C₀*P^(k-1)) (hr : I*J ≤ C₀*R^k)
    (hR : 1 ≤ R) :
    width I L ≤ 2*(C₀*P^k) ∧ width I L ≤ (2*C₀*R)^k := by
  have h := (width_bounds hi hl).2.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (zero_le_one.trans hi) hj) (by norm_num))
  constructor
  · exact h.trans (mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hp (by omega)) (by linarith))) (by norm_num))
  · refine h.trans ((mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
    rw [← mul_assoc,mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by omega))
      (pow_nonneg (by linarith) _)

theorem translation_size {A B a b : ℤ} (hp : 1 ≤ P) (hc : 1 ≤ C₀)
    (hi : 1 ≤ I) (hj : 1 ≤ J) (ha : I*J ≤ C₀*P^(k-1))
    (hA : |(A : ℝ)| ≤ C₀*P^k) (hB : |(B : ℝ)| ≤ C₀*P^k)
    (hx : |(a : ℝ)| ≤ 3*I) (hy : |(b : ℝ)| ≤ 3*J) :
    |((A*a+B*b : ℤ) : ℝ)| ≤ 6*C₀^2*P^(2*k) := by
  have h := ha.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hp (show k-1 ≤ k by omega)) (zero_le_one.trans hc))
  have hi' := (le_mul_of_one_le_right (zero_le_one.trans hi) hj).trans h
  have hj' := (le_mul_of_one_le_left (zero_le_one.trans hj) hi).trans h
  push_cast
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,mul_comm 2 k,pow_mul]
  apply le_trans (b := C₀*P^k*(3*(C₀*P^k))+C₀*P^k*(3*(C₀*P^k)))
  · apply add_le_add
    · exact mul_le_mul hA (hx.trans (by gcongr)) (abs_nonneg _) ((abs_nonneg _).trans hA)
    · exact mul_le_mul hB (hy.trans (by gcongr)) (abs_nonneg _) ((abs_nonneg _).trans hB)
  · exact le_of_eq (by ring)

theorem scale_height (hp : 1 ≤ P) (hc : 1 ≤ C₀) (hh : 6*C₀^2 ≤ P) (k : ℕ) :
    2*(C₀*P^k) ≤ P^(2*k+1) ∧ 6*C₀^2*P^(2*k) ≤ P^(2*k+1) := by
  have hl : 2*C₀ ≤ P := by nlinarith
  rw [← mul_assoc,pow_succ,mul_comm (P^(2*k))]
  exact ⟨mul_le_mul hl (pow_le_pow_right₀ hp (by omega))
    (pow_nonneg (by linarith) _) (by linarith),
    mul_le_mul_of_nonneg_right hh (pow_nonneg (by linarith) _)⟩

theorem scale_gap (hi : 1 ≤ I) (hj : 1 ≤ J) (hs : 1 ≤ S)
    (hl : S^2 ≤ P) (ha : I*J ≤ C₀*P) {d d' : ℝ}
    (hd : 0 < d) (hd' : 0 < d') (h : d*d'*(1+3*C₀) < S) :
    d * (d' * (width I (S^2) * width J (S^2) * S)) < P := by
  have s0 : 0 < S := by linarith
  have p0 := (sq_pos_of_pos s0).trans_le hl
  have hw := width_area hi hj (one_le_pow₀ hs (n := 2))
  have ht : width I (S^2) * width J (S^2) * S^2 ≤ (1+3*C₀)*P := by
    apply le_trans (mul_le_mul_of_nonneg_right hw (sq_nonneg S))
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    linarith
  apply (mul_lt_mul_iff_left₀ s0).mp
  calc
    _ = d*d'*(width I (S^2) * width J (S^2) * S^2) := by ring
    _ ≤ d*d'*((1+3*C₀)*P) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ < _ := by rw [← mul_assoc,mul_comm P]; exact mul_lt_mul_of_pos_right h p0

end PolySieve

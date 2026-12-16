import PolySieve.Order
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.NumberTheory.Divisors

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open Filter

theorem factor_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ P : ℕ, ∀ p : ℕ, 2 ≤ p → ∀ n : ℕ,
      (n:ℝ)+1 ≤ (if p < P then K else 1)*((p:ℝ)^n)^ε := by
  have ht : Tendsto (fun p : ℕ => (p:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨P,hP⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 2)
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have h0 : 0 < r-1 := by linarith
  let K := 1+(r-1)⁻¹
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,hK,P,?_⟩
  intro p hp n
  have p0 := Nat.cast_nonneg (α := ℝ) p
  rw [← Real.rpow_natCast_mul p0,mul_comm (n:ℝ),Real.rpow_mul_natCast p0]
  split_ifs with h
  · have hr' : r ≤ (p:ℝ)^ε := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
    have hb := one_add_mul_le_pow (show -2 ≤ r-1 by linarith) n
    rw [show 1+(r-1) = r by ring] at hb
    have h1 : (n:ℝ) ≤ (r-1)⁻¹*r^n := (le_inv_mul_iff₀ h0).mpr (by linarith)
    apply le_trans (b := K*r^n)
    · unfold K
      rw [add_mul,one_mul]
      linarith [one_le_pow₀ hr.le (n := n)]
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hr' n) (by linarith)
  · rw [one_mul]
    have h1 : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self : n+1 ≤ 2^n)
    exact h1.trans (pow_le_pow_left₀ (by norm_num) (hP p (le_of_not_gt h)) _)

theorem divisor_subpower {ε : ℝ} (hε : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ) ≤ C₀*(n:ℝ)^ε := by
  obtain ⟨K,hK,P,h⟩ := factor_bound hε
  have k0 := zero_lt_one.trans_le hK
  refine ⟨K^P,by positivity,?_⟩
  intro n hn
  have hp : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
    rw [← Nat.support_factorization]
    exact Nat.factorization_prod_pow_eq_self hn.ne'
  have hr : (∏ p ∈ n.primeFactors, ((p:ℝ)^n.factorization p)^ε) = (n:ℝ)^ε := by
    rw [Real.finset_prod_rpow _ _ (by intros; positivity)]
    congr 1
    exact_mod_cast hp
  have hw : (∏ p ∈ n.primeFactors, if p < P then K else 1) ≤ K^P := by
    rw [← Finset.prod_filter,Finset.prod_const]
    apply pow_le_pow_right₀ hK
    apply le_trans _ (Finset.card_range P).le
    exact Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  rw [Nat.card_divisors hn.ne',Nat.cast_prod]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < P then K else 1)*((p:ℝ)^n.factorization p)^ε :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun _ ht =>
        h _ (Nat.prime_of_mem_primeFactors ht).two_le _)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,hr]
      exact mul_le_mul_of_nonneg_right hw (by positivity)

end PolySieve

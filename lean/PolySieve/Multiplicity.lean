import PolySieve.Products
import PolySieve.Divisors

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open RadicalSieve

variable {Q ε : ℝ} {h l : ℕ}

theorem fibre_divisors (hh : 1 ≤ h) (hq : 0 < Q) {x : Tuple l} (hx : x ∈ box l Q) :
    (fibre h l Q (productModulus h x)).card ≤ (productValue x).divisors.card^l := by
  rw [← tuples_card]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨_,he⟩ := Finset.mem_filter.mp hy
  have hv := (modulus_inj hh y x).mp (Int.ofNat_inj.mp he)
  apply Fintype.mem_piFinset.mpr
  intro i
  refine Nat.mem_divisors.mpr ⟨?_,(product_pos hq hx).ne'⟩
  rw [← hv]
  exact Finset.dvd_prod_of_mem y (Finset.mem_univ i)

/-- Uniform in the outer exponent, since the product is determined by the value. -/
theorem multiplicity (hl : 1 ≤ l) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℕ, 1 ≤ h → ∀ Q : ℝ, 2 ≤ Q →
      (rStar h l Q:ℝ) ≤ K*Q^ε := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  let δ := ε/l/l
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C₀,hc,h⟩ := divisor_subpower hd
  refine ⟨C₀^l*2^ε,by positivity,?_⟩
  intro h' hh Q hq
  have h0 : 0 < Q := by linarith
  obtain ⟨x,hx,hstar⟩ := Finset.exists_mem_eq_sup (box l Q) (box_nonempty l hq)
    (fun y => (fibre h' l Q (productModulus h' y)).card)
  have hu := h (productValue x) (product_pos h0 hx)
  have hv := Real.rpow_le_rpow (Nat.cast_nonneg _) (product_range h0 hx).2 hd.le
  have hb := hu.trans (mul_le_mul_of_nonneg_left hv hc.le)
  rw [rStar,hstar]
  calc
    _ ≤ ((productValue x).divisors.card:ℝ)^l := by exact_mod_cast fibre_divisors hh h0 hx
    _ ≤ (C₀*((2*Q)^l)^δ)^l := pow_le_pow_left₀ (by positivity) hb l
    _ = _ := by
      have hδ : (l:ℝ)*δ*l = ε := by unfold δ; field_simp
      rw [mul_pow,← Real.rpow_natCast_mul (by positivity : 0 ≤ 2*Q),
        ← Real.rpow_mul_natCast (by positivity : 0 ≤ 2*Q),hδ,Real.mul_rpow (by norm_num) h0.le,
        mul_assoc]

theorem multiplicity_compare (h l : ℕ) (hq : 2 ≤ Q) (M : ℤ) (N : ℕ) (z : ℤ → ℂ) :
    familySum (box l Q) (productModulus h) M N z ≤
      rStar h l Q * polySum (plusOne h) ((2*Q)^l) M N z := by
  have hb := Finset.sum_fiberwise_of_maps_to' (fun _ hx => product_input h hq hx)
    (fun y => modulusSum M N z (modulus (plusOne h) y))
    (s := box l Q) (g := productValue)
  simp only [plusOne_modulus] at hb
  unfold familySum polySum
  unfold familySum
  simp only [productModulus,plusOne_modulus]
  rw [← hb,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  let U := (box l Q).filter fun x => productValue x = y
  have hu : U ⊆ fibre h l Q ((y^h+1:ℕ):ℤ) := by
    intro x hx
    obtain ⟨hx',he⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx',by rw [productModulus,he]⟩
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by
    exact_mod_cast (Finset.card_le_card hu).trans (fibre_le_star ..)) (modulus_nonneg ..)

theorem box_comparison (h l : ℕ) (hq : 2 ≤ Q) {N T : ℕ} (hn : 0 < N) (ht : N ≤ T) :
    boxDelta h l Q N ≤ rStar h l Q*delta (plusOne h) ((2*Q)^l) T := by
  apply best_le hn
  intro M z
  refine (multiplicity_compare h l hq M N z).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (family_le _ _ M z hn).trans (mul_le_mul_of_nonneg_right (best_mono _ _ hn ht)
    (energy_nonneg ..))

end PolySieve

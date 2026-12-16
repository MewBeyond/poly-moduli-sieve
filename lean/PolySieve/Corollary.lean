import PolySieve.ShiftCluster

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open Filter RadicalSieve

variable {k : ℕ} {a b c : ℤ}

theorem shifted_eventual_input (hk : 1 ≤ k) (ha : 0 < a) (hb : 0 < b) (r c : ℤ) :
    ∀ᶠ Q in atTop, (inputs (shifted k a b r c) Q).Nonempty := by
  obtain ⟨_,_,h⟩ := eventually_good hk (shifted_degree k ha hb r c)
    (shifted_lead hk ha hb r c)
  filter_upwards [h,eventually_ge_atTop 2] with Q hg hq
  exact good_input hq hg

/-- The all-scale lower bound needs a nonempty family even for a positive leading term. -/
theorem shifted_lower (hk : 1 ≤ k) (ha : 0 < a) (hb : 0 < b) (r : ℤ) (hc : c ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ Q : ℝ, 2 ≤ Q → (inputs (shifted k a b r c) Q).Nonempty →
      ∀ N : ℕ, Q^(k+1) ≤ (N:ℝ) → A*mainTerm k Q N ≤ delta (shifted k a b r c) Q N := by
  obtain ⟨D,hD,h⟩ := eventually_good hk (shifted_degree k ha hb r c)
    (shifted_lead hk ha hb r c)
  obtain ⟨Q₀,hg⟩ := eventually_atTop.mp h
  let B := max (1+Q₀^2) (shiftCost b c D)
  have hB : 0 < B := (by positivity : (0:ℝ) < 1+Q₀^2).trans_le (le_max_left ..)
  refine ⟨B⁻¹,by positivity,?_⟩
  intro Q hq hp N hn
  have h1 : 1 ≤ Q := by linarith
  have hN := length_pos h1 hn
  have hs := (Nat.cast_nonneg N (α := ℝ)).trans (input_frequency (zero_le_one.trans h1) hp hN)
  apply (inv_mul_le_iff₀ hB).mpr
  rcases le_total Q Q₀ with h'|h'
  · exact (bounded_Q_lower k (zero_le_one.trans h1) hN hp h').trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) hs)
  · exact (shifted_good_lower hk hb hc hq hn hD (hg Q h')).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hs)

/-- Corollary 2. The left inequality is proved separately without geometric inputs. -/
theorem corollary_two (V : TwoDimVojtaReduction) (W : CurveIntegralParametrisation)
    (hk : 2 ≤ k) (ha : 0 < a) (hb : 0 < b) (r : ℤ) (hc : c ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ Q : ℝ, 2 ≤ Q → (inputs (shifted k a b r c) Q).Nonempty →
      ∀ N : ℕ, Q^(k+1) ≤ (N:ℝ) →
      A*mainTerm k Q N ≤ delta (shifted k a b r c) Q N ∧
      delta (shifted k a b r c) Q N ≤ B*Q^ε*mainTerm k Q N := by
  obtain ⟨A,hA,hl⟩ := shifted_lower (show 1 ≤ k by omega) ha hb r hc
  obtain ⟨B,hB,hu⟩ := theorem_one V W hk (shifted_degree k ha hb r c) he
  exact ⟨A,B,hA,hB,fun Q hq hp N hn => ⟨hl Q hq hp N hn,(hu Q hq N hn).1⟩⟩

theorem empty_delta {f : ℤ[X]} {Q : ℝ} (h : inputs f Q = ∅) {N : ℕ} (hn : 0 < N) :
    delta f Q N = 0 := by
  apply le_antisymm
  · apply best_le hn
    intro M z
    simp [familySum,h]
  · apply best_ge hn (M := 0) (z := probe 0)
      (by rw [probe_energy]; exact_mod_cast hn)
    simp [familySum,h]

theorem small_shift_example (N : ℕ) (hn : 0 < N) :
    delta (shifted 3 1 1 (-10) 1) 2 N = 0 := by
  apply empty_delta _ hn
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  rw [inputs,Finset.mem_filter,Finset.mem_Icc,Nat.floor_ofNat,shifted_value] at hq
  obtain ⟨⟨h1,h2⟩,h⟩ := hq
  interval_cases q <;> norm_num at h

end PolySieve

import PolySieve.LocalCount

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open Filter RadicalSieve

variable {f : ℤ[X]} {δ K N R θ Q P₀ A : ℝ}

theorem dyadic_recursion (hδ : 0 < δ) (hP : 2 ≤ P₀)
    (hb : ∀ P ≥ P₀, LocalBound f δ K P)
    (ha : ((nodes (inputs f P₀) (modulus f)).card : ℝ) ≤ A)
    (hk : A*(1/2:ℝ)^δ+K ≤ A) (hr : 1 ≤ R) (m : ℕ)
    (hm : Q ≤ m) (hq : 1 ≤ Q) (hn : Q^(f.natDegree+1) ≤ N)
    (hs : Q^(2*f.natDegree) ≤ R^f.natDegree*N)
    {t : Finset (Node ℕ)} (ht : t ⊆ nodes (inputs f Q) (modulus f))
    (hw : ∀ i ∈ t, OnArc θ (1/N) (position (modulus f) i)) :
    (t.card : ℝ) ≤ A*Q^δ*R := by
  induction m generalizing Q t with
  | zero => rw [Nat.cast_zero] at hm; linarith
  | succ m ih =>
    have q0 := zero_lt_one.trans_le hq
    have a0 := (Nat.cast_nonneg _).trans ha
    by_cases h : Q ≤ P₀
    · have h' := Finset.card_le_card (ht.trans (input_inclusion (by linarith) h))
      have e := (Nat.cast_le (α := ℝ)).mpr h'
      exact e.trans (ha.trans ((le_mul_of_one_le_right a0 (Real.one_le_rpow hq hδ.le)).trans
        (le_mul_of_one_le_right (by positivity) hr)))
    push Not at h
    rw [Nat.cast_succ] at hm
    let p := fun i : Node ℕ => (i.1 : ℝ) ≤ Q/2
    have hlt : t.filter p ⊆ nodes (inputs f (Q/2)) (modulus f) := by
      intro i hi
      obtain ⟨hi',hlo⟩ := Finset.mem_filter.mp hi
      obtain ⟨hg,hg'⟩ := Finset.mem_sigma.mp (ht hi')
      obtain ⟨h1,_,h2⟩ := (mem_inputs q0.le).mp hg
      exact Finset.mem_sigma.mpr ⟨(mem_inputs (by positivity)).mpr ⟨h1,hlo,h2⟩,hg'⟩
    have hh (n : ℕ) := pow_le_pow_left₀ (by positivity : 0 ≤ Q/2) (show Q/2 ≤ Q by linarith) n
    have hlow := ih (by linarith : Q/2 ≤ m) (by linarith) ((hh _).trans hn)
      ((hh _).trans hs) hlt (fun i hi => hw _ (Finset.mem_filter.mp hi).1)
    have hup := hb Q h.le N R θ hn hr hs (t.filter fun i => ¬ p i)
      ((Finset.filter_subset _ _).trans ht) (fun i hi => hw _ (Finset.mem_filter.mp hi).1)
      (fun i hi => lt_of_not_ge (Finset.mem_filter.mp hi).2)
    rw [← Finset.filter_card_add_filter_neg_card_eq_card (s := t) p,Nat.cast_add]
    apply (add_le_add hlow hup).trans
    rw [show Q/2 = 1/2*Q by ring,Real.mul_rpow (by norm_num) q0.le]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
        (Real.rpow_nonneg q0.le δ)) (zero_le_one.trans hr))

/-- Interval occupancy, uniform in the location, with repeated input values counted. -/
theorem cluster_bound (V : TwoDimVojtaReduction) (W : CurveIntegralParametrisation)
    (hf : 2 ≤ f.natDegree) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ Q N R θ : ℝ, 1 ≤ Q → Q^(f.natDegree+1) ≤ N →
      1 ≤ R → Q^(2*f.natDegree) ≤ R^f.natDegree*N →
      ∀ t ⊆ nodes (inputs f Q) (modulus f),
      (∀ i ∈ t, OnArc θ (1/N) (position (modulus f) i)) → (t.card : ℝ) ≤ A*Q^ε*R := by
  let δ := min ε 1
  have hd : 0 < δ := lt_min he zero_lt_one
  obtain ⟨K,hk,hb⟩ := eventually_local V W hf hd (min_le_right _ _)
  obtain ⟨P₀,h⟩ := eventually_atTop.mp (hb.and (eventually_ge_atTop 2))
  let M : ℝ := (nodes (inputs f P₀) (modulus f)).card
  let A := M+K/(1-(1/2:ℝ)^δ)
  have m0 : 0 ≤ M := Nat.cast_nonneg _
  have ht : 0 < 1-(1/2:ℝ)^δ :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hd)
  have h0 : 0 < A := by unfold A; positivity
  have hm : M ≤ A := le_add_of_nonneg_right (by positivity)
  have hg : A*(1/2:ℝ)^δ+K ≤ A := by
    have hka : K/(1-(1/2:ℝ)^δ) ≤ A := le_add_of_nonneg_left m0
    linarith [(div_le_iff₀ ht).mp hka]
  refine ⟨A,h0,?_⟩
  intro Q N R θ hq hn hr hs t hts hw
  refine (dyadic_recursion hd (h _ le_rfl).2 (fun P hp => (h P hp).1)
    hm hg hr _ (Nat.le_ceil Q) hq hn hs hts hw).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq (min_le_left _ _)) h0.le) (zero_le_one.trans hr)

end PolySieve

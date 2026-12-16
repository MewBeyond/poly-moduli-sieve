import PolySieve.Products

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


variable {h l d N : ℕ} {Q : ℝ}

theorem full_product_dvd {x : Tuple l} (h : ℕ) (ha : ∀ i, d ∣ x i) :
    d^(h*l) ∣ productValue x ^ h := by
  have hd : d^l ∣ productValue x := by
    have he := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (fun _ => d) x
      (fun i _ => ha i)
    simpa [productValue] using he
  rw [mul_comm h l,pow_mul]
  exact pow_dvd_pow_of_dvd hd h

theorem product_fraction {x : Tuple l} (hq : 2 ≤ Q) (hn : 0 < N) (hd : 0 < d)
    (hx : x ∈ box l Q) (ha : ∀ i, d ∣ x i)
    (hs : 16*1*N ≤ (d:ℝ)^(h*l)*Q^(h*l)) :
    ∃ a ∈ reduced (productModulus h x),
      |(a:ℝ)/productModulus h x-((1:ℤ):ℝ)/((d:ℤ)^(h*l):ℤ)| ≤ 1/(8*(N:ℝ)) := by
  have q0 : 0 < Q := by linarith
  have hp : 0 < productValue x ^ h := pow_pos (product_pos q0 hx) h
  have hb : 2 ≤ productModulus h x := by unfold productModulus; omega
  have he : (1:ℤ) ≡ 1*(productModulus h x:ℤ) [ZMOD (d:ℤ)^(h*l)] := by
    rw [Int.modEq_iff_dvd,one_mul,productModulus,Int.natCast_add,Int.natCast_one,
      add_sub_cancel_right,← Int.natCast_pow,Int.natCast_dvd_natCast]
    exact full_product_dvd h ha
  have hf : Q^(h*l) ≤ 1*(productModulus h x:ℝ) := by
    rw [mul_comm h l,pow_mul,one_mul,productModulus,Nat.cast_add,Nat.cast_pow]
    exact (pow_le_pow_left₀ (by positivity) (product_range q0 hx).1 _).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  exact rational_hit hn hb zero_lt_one
    (one_le_pow₀ (by exact_mod_cast hd)) he (hit_scale zero_lt_one hf hs)

theorem box_cluster (hq : 2 ≤ Q) (hn : 0 < N) (hd : 0 < d)
    (hs : 16*1*N ≤ (d:ℝ)^(h*l)*Q^(h*l)) (hl : (d:ℝ) ≤ Q/2) :
    ∃ u : ℝ, 0 ≤ u ∧ Q ≤ 4*d*u ∧ (N:ℝ)*u^l/4 ≤ boxDelta h l Q N := by
  obtain ⟨U,hU,hclass⟩ := left_closed_multiples hd (show (d:ℝ) ≤ Q by linarith)
  refine ⟨U.card,Nat.cast_nonneg _,by linarith,?_⟩
  have ht : tuples l U ⊆ box l Q := by
    intro x hx
    apply box_iff.mpr
    intro i
    have he := hclass _ (Fintype.mem_piFinset.mp hx i)
    exact ⟨he.1,he.2.1⟩
  rw [← Nat.cast_pow,← tuples_card]
  apply cluster_gain (b := productModulus h) (θ := ((1:ℤ):ℝ)/((d:ℤ)^(h*l):ℤ)) hn ht
  intro x hx
  exact product_fraction hq hn hd (ht hx)
    (fun i => (hclass _ (Fintype.mem_piFinset.mp hx i)).2.2) hs

theorem box_lower_cost (hh : 1 ≤ h) (hl : 1 ≤ l) (hq : 2 ≤ Q)
    (hn : Q^(h*l+l) ≤ (N:ℝ)) :
    mainTerm h (Q^l) N ≤ (1+4*(4*(16*1*2:ℝ))^l)*boxDelta h l Q N := by
  have h1 : 1 ≤ Q := by linarith
  have q0 := zero_lt_one.trans_le h1
  have hk : 1 ≤ h*l := Nat.mul_pos hh hl
  have hN := length_pos h1 hn
  have hn' : (0:ℝ) < N := by exact_mod_cast hN
  have ht := target_ge (le_refl 1) h1
    ((pow_le_pow_right₀ h1 (Nat.le_add_right (h*l) l)).trans hn)
  let d := ⌈targetStep (h*l) 1 Q N⌉₊
  have hd : 0 < d := Nat.ceil_pos.mpr (zero_lt_one.trans_le ht)
  obtain ⟨hs,he⟩ := target_bounds hk (le_refl 1) q0 hn' (by norm_num : (0:ℝ) < 2)
    (Nat.le_ceil _) (round_up ht)
  obtain ⟨x,hx⟩ := box_nonempty l hq
  have hb : (N:ℝ) ≤ boxDelta h l Q N :=
    single_frequency hN hx (Nat.succ_pos _)
  rw [mainTerm_eq h _ hn',extra_product hl _ hn']
  exact lower_from_steps l (Nat.cast_pos.mpr hd) (by norm_num)
    (extra_nonneg _ _ hn'.le) hn'.le hb he (box_cluster hq hN hd hs)

/-- The lower constant can be chosen independently of h. -/
theorem box_lower (hl : 1 ≤ l) :
    ∃ A : ℝ, 0 < A ∧ ∀ h : ℕ, 1 ≤ h → ∀ Q : ℝ, 2 ≤ Q →
    ∀ N : ℕ, Q^(h*l+l) ≤ (N:ℝ) → A*mainTerm h (Q^l) N ≤ boxDelta h l Q N := by
  let D := 1+4*(4*(16*1*2:ℝ))^l
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D⁻¹,inv_pos.mpr hd,?_⟩
  intro h hh Q hq N hn
  exact (inv_mul_le_iff₀ hd).mpr (box_lower_cost hh hl hq hn)

end PolySieve

import PolySieve.Congruence

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


/-- An exact number of representatives in a finite arithmetic progression. -/
theorem residue_progression (m L : ℕ) {d : ℕ} (hd : 0 < d) (s : ℤ) :
    ∃ U : Finset ℕ, U.card = L ∧
      ∀ q ∈ U, m ≤ q ∧ q < m+d*L ∧ (q:ℤ) ≡ s [ZMOD (d:ℤ)] := by
  let r := ((s-m)%(d:ℤ)).toNat
  have h0 : (0:ℤ) < d := by exact_mod_cast hd
  have hr : (r:ℤ) = (s-m)%(d:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')
  have hr' : r < d := by
    exact_mod_cast hr.trans_lt (Int.emod_lt_of_pos _ h0)
  let p := fun i : ℕ => m+r+d*i
  refine ⟨(Finset.range L).image p,?_,?_⟩
  · rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  intro q hq
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
  have hl := Nat.mul_le_mul_left d (Finset.mem_range.mp hi : i+1 ≤ L)
  rw [Nat.mul_succ] at hl
  refine ⟨by unfold p; omega,by unfold p; omega,?_⟩
  have he : (r:ℤ) ≡ s-m [ZMOD (d:ℤ)] := by
    rw [hr]; exact Int.emod_emod ..
  unfold p
  push_cast
  apply Int.modEq_iff_dvd.mpr
  obtain ⟨z,hz⟩ := he.dvd
  exact ⟨z-i,by linear_combination hz⟩

theorem floor_count {X : ℝ} {d : ℕ} (hd : 0 < d) (hx : (d:ℝ) ≤ X) :
    X ≤ 2*d*(⌊X/d⌋₊:ℝ) ∧ (d:ℝ)*⌊X/d⌋₊ ≤ X := by
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have h1 : 1 ≤ X/d := (one_le_div d0).mpr hx
  have hf : 1 ≤ (⌊X/d⌋₊:ℝ) := by
    exact_mod_cast Nat.le_floor (by simpa only [Nat.cast_one] using h1 : ((1:ℕ):ℝ) ≤ X/d)
  constructor
  · have hm : X/d ≤ 2*(⌊X/d⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (X/d)]
    exact ((div_le_iff₀ d0).mp hm).trans_eq (by ring)
  · rw [mul_comm]; exact (le_div_iff₀ d0).mp (Nat.floor_le (by linarith))

theorem right_closed_class {Q : ℝ} {d : ℕ} (hd : 0 < d)
    (hq : (d:ℝ) ≤ Q/2) (s : ℤ) :
    ∃ U : Finset ℕ, Q ≤ 4*d*(U.card:ℝ) ∧
      ∀ q ∈ U, Q/2 < (q:ℝ) ∧ (q:ℝ) ≤ Q ∧ (q:ℤ) ≡ s [ZMOD (d:ℤ)] := by
  obtain ⟨U,hu,h⟩ := residue_progression (⌊Q/2⌋₊+1) ⌊Q/2/d⌋₊ hd s
  obtain ⟨hl,hr⟩ := floor_count hd hq
  refine ⟨U,by rw [hu]; linarith,?_⟩
  intro q hq'
  obtain ⟨hm,hm',hs⟩ := h q hq'
  have hm0 : (⌊Q/2⌋₊:ℝ)+1 ≤ q := by exact_mod_cast hm
  have hm1 : (q:ℝ) ≤ (⌊Q/2⌋₊:ℝ)+d*(⌊Q/2/d⌋₊:ℝ) :=
    by exact_mod_cast (show q ≤ ⌊Q/2⌋₊+d*⌊Q/2/d⌋₊ by omega)
  exact ⟨(Nat.lt_floor_add_one _).trans_le hm0,
    by linarith [Nat.floor_le ((Nat.cast_nonneg _).trans hq)],hs⟩

theorem left_closed_multiples {Q : ℝ} {d : ℕ} (hd : 0 < d)
    (hq : (d:ℝ) ≤ Q) :
    ∃ U : Finset ℕ, Q ≤ 2*d*(U.card:ℝ) ∧
      ∀ q ∈ U, Q ≤ (q:ℝ) ∧ (q:ℝ) < 2*Q ∧ d ∣ q := by
  obtain ⟨U,hu,h⟩ := residue_progression ⌈Q⌉₊ ⌊Q/d⌋₊ hd 0
  obtain ⟨hl,hr⟩ := floor_count hd hq
  refine ⟨U,by rwa [hu],?_⟩
  intro q hq'
  obtain ⟨hm,hm',hs⟩ := h q hq'
  have hm0 : (⌈Q⌉₊:ℝ) ≤ q := by exact_mod_cast hm
  have hm1 : (q:ℝ)+1 ≤ (⌈Q⌉₊:ℝ)+d*(⌊Q/d⌋₊:ℝ) :=
    by exact_mod_cast (show q+1 ≤ ⌈Q⌉₊+d*⌊Q/d⌋₊ by omega)
  exact ⟨(Nat.le_ceil _).trans hm0,
    by linarith [Nat.ceil_lt_add_one ((Nat.cast_nonneg _).trans hq)],
    by exact_mod_cast Int.modEq_zero_iff_dvd.mp hs⟩

end PolySieve

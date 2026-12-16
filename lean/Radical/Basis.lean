import Radical.Plane

/-! Gauss reduction of the sheared lattice. -/
namespace RadicalSieve.Plane

noncomputable section

lemma bezout_vector {p : V} (hp : p.1.gcd p.2 = 1) : ∃ q : V, det p q = 1 := by
  refine ⟨(-p.1.gcdB p.2, p.1.gcdA p.2), ?_⟩
  have h := Int.gcd_eq_gcd_ab p.1 p.2
  rw [hp, Nat.cast_one] at h
  simpa [det] using h.symm

lemma gcd_of_basis {p q : V} (h : det p q = 1) : p.1.gcd q.1 = 1 := by
  apply Int.gcd_eq_one_iff.mpr
  intro c hc hd
  rw [← h]
  exact dvd_sub (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_right hd _)

variable (θ D : ℝ)

lemma reduce_second {p : V} (hp : 0 < len θ D p) (q : V) (hd : det p q = 1) :
    ∃ r : V, det p r = 1 ∧ |dot θ D p r| ≤ len θ D p ^ 2 / 2 := by
  let c := dot θ D p q / len θ D p ^ 2
  let n := round c
  refine ⟨q - scale n p, ?_, ?_⟩
  · convert hd using 1
    simp only [det, Prod.fst_sub, Prod.snd_sub, scale]
    ring
  · have e : dot θ D p (q - scale n p) = (c - n) * len θ D p ^ 2 := by
      rw [sub_mul, show c * len θ D p ^ 2 = dot θ D p q from
        div_mul_cancel₀ _ (by positivity)]
      rw [len_sq]
      simp only [dot, Y, scale, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_mul]
      ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg (len θ D p))]
    dsimp only [n]
    linarith only [mul_le_mul_of_nonneg_right (abs_sub_round c) (sq_nonneg (len θ D p))]

lemma reduced_area {p q : V} (hD : 1 ≤ D) (hp : Short θ D p) (hd : det p q = 1)
    (hred : |dot θ D p q| ≤ len θ D p ^ 2 / 2) :
    len θ D p ≤ len θ D q ∧ D ≤ len θ D p * len θ D q ∧
    3 * (len θ D p * len θ D q)^2 ≤ 4 * D^2 ∧
    3 * len θ D p * len θ D q ≤ 4 * D := by
  have hq : q ≠ 0 := by
    intro h
    simp [h, det] at hd
  have h := hp.2 _ hq
  have hp0 := len_nonneg θ D p
  have hq0 := len_nonneg θ D q
  have harea := area_le θ D p q
  have hid := lagrange θ D p q
  have d0 : 0 < D := by linarith
  simp only [hd, Int.cast_one, mul_one, abs_of_pos d0] at harea hid
  have hsq : dot θ D p q ^ 2 ≤ (len θ D p * len θ D q / 2) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ len θ D p * len θ D q / 2)]
    exact hred.trans (by rw [sq]; gcongr)
  have he : 3 * (len θ D p * len θ D q)^2 ≤ 4 * D^2 := by
    linarith only [hsq, hid]
  refine ⟨h, harea, he, ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [he, sq_nonneg D]

end
end RadicalSieve.Plane

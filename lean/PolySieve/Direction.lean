import PolySieve.Weight

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve

variable {P : Bi ℚ} {d r : ℕ}

/-- A nonzero coefficient on the highest diagonal, also for constants. -/
theorem actual_degree (hp : P ≠ 0) (hr : DegreeLE P r) :
    ∃ d ≤ r, DegreeLE P d ∧ ∃ j ≤ d, bcoeff P (d-j) j ≠ 0 := by
  classical
  have h : ∃ d, DegreeLE P d := ⟨r,hr⟩
  let d := Nat.find h
  have hd : DegreeLE P d := Nat.find_spec h
  refine ⟨d,Nat.find_min' h hr,hd,?_⟩
  by_contra! hz
  have hle (i j : ℕ) (hi : d ≤ i+j) : bcoeff P i j = 0 := by
    rcases hi.eq_or_lt with e|e
    · convert hz j (by omega) using 2
      omega
    · exact hd _ _ e
  by_cases h0 : d = 0
  · apply hp
    ext j i
    simp only [coeff_zero]
    exact hle i j (by omega)
  · exact Nat.find_min h (m := d-1) (by change d-1 < d; omega)
      (fun i j hij => hle i j (by omega))

def direction (P : Bi ℚ) (d : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (d+1), C ((bcoeff P (d-j) j : ℚ) : ℂ) * X^(d-j)

theorem direction_ne (hj : ∃ j ≤ d, bcoeff P (d-j) j ≠ 0) :
    direction P d ≠ 0 := by
  obtain ⟨j,hj,hn⟩ := hj
  intro h
  have he := congrArg (fun p : ℂ[X] => p.coeff (d-j)) h
  simp only [direction,finset_sum_coeff,coeff_C_mul_X_pow,coeff_zero] at he
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))] at he
  · rw [if_pos rfl] at he
    exact hn (by exact_mod_cast he)
  · intro i hi hi'
    rw [Finset.mem_range] at hi
    exact if_neg (by omega)

theorem choose_direction (hp : P ≠ 0) (hr : DegreeLE P r)
    {A B : ℤ} (hab : A.gcd B = 1) :
    ∃ d ≤ r, DegreeLE P d ∧ ∃ s : ℕ, s ≤ d+1 ∧
      (B : ℂ) - s * (A : ℂ) ≠ 0 ∧ (direction P d).eval (-(s : ℂ)) ≠ 0 := by
  classical
  obtain ⟨d,hd,hp',ht⟩ := actual_degree hp hr
  refine ⟨d,hd,hp',?_⟩
  let g : ℂ[X] := C (B : ℂ) + C (A : ℂ)*X
  have hg : g ≠ 0 := by
    intro e
    have ha := congrArg (fun p : ℂ[X] => p.coeff 1) e
    have hb := congrArg (fun p : ℂ[X] => p.coeff 0) e
    simp only [g,coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_zero] at ha hb
    norm_num at ha hb
    simp [ha,hb] at hab
  let f := g * direction P d
  have hf : f ≠ 0 := mul_ne_zero hg (direction_ne ht)
  have hdeg : f.natDegree ≤ d+1 := by
    have hg' : g.natDegree ≤ 1 := by
      unfold g
      rw [natDegree_C_add]
      exact (natDegree_C_mul_le ..).trans_eq natDegree_X
    have hh : (direction P d).natDegree ≤ d := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow]; omega)
    exact natDegree_mul_le.trans (by omega)
  let u : ℕ → ℂ := fun s => -(s : ℂ)
  have hu : Function.Injective u := by
    intro x y h
    dsimp [u] at h
    exact_mod_cast neg_injective h
  by_contra! hn
  have hs : (Finset.range (d+2)).image u ⊆ f.roots.toFinset := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hs
    rw [Multiset.mem_toFinset,mem_roots hf,IsRoot.def]
    simp only [f,g,u,eval_mul,eval_add,eval_C,eval_X]
    by_cases h : (B : ℂ) - s * (A : ℂ) = 0
    · rw [show (B : ℂ)+(A : ℂ) * -(s : ℂ) = 0 by linear_combination h, zero_mul]
    · rw [hn s (by omega) h,mul_zero]
  have hc := (Finset.card_le_card hs).trans
    (f.roots.toFinset_card_le.trans ((card_roots' f).trans hdeg))
  rw [Finset.card_image_of_injective _ hu,Finset.card_range] at hc
  omega

end PolySieve

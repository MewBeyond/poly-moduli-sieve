import ModularBoxes.Definitions
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve

/-! The actual (m+n)-row Sylvester matrix, including a constant derivative. -/

variable {R S : Type} [CommRing R] [CommRing S] {m n : ℕ}

def polyVec (x : Fin n → R) : R[X] := ∑ i, C (x i) * X ^ i.val

theorem polyVec_coeff (x : Fin n → R) (i : Fin n) : (polyVec x).coeff i.val = x i := by
  simp [polyVec,finset_sum_coeff,Fin.val_inj]

theorem polyVec_lt [Nontrivial R] (hn : 0 < n) (x : Fin n → R) :
    (polyVec x).natDegree < n := by
  refine lt_of_le_of_lt (b := n-1) ?_ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

theorem shiftEntry (f : R[X]) (hf : f.natDegree ≤ m) (i j : ℕ) :
    (if i ∈ Set.Icc j (j+m) then f.coeff (i-j) else 0) = (X ^ j * f).coeff i := by
  simp only [coeff_X_pow_mul', Set.mem_Icc]
  split_ifs with h h
  · rfl
  · omega
  · exact (coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i-j)).symm
  · rfl

theorem sylvester_action {f g : R[X]} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (x : Fin (n+m) → R) (i : Fin (n+m)) :
    (sylvester f g m n).mulVec x i =
      (polyVec (x ∘ Fin.castAdd m) * f + polyVec (x ∘ Fin.natAdd n) * g).coeff i.val := by
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_add]
  simp only [sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right,
    shiftEntry f hf,shiftEntry g hg,polyVec,Finset.sum_mul,coeff_add,finset_sum_coeff,
    mul_assoc,coeff_C_mul,Function.comp_apply]
  simp only [mul_comm]

theorem map_resultant (φ : R →+* S) (f g : R[X]) (m n : ℕ) :
    φ (resultant f g m n) = resultant (f.map φ) (g.map φ) m n := by
  rw [resultant,resultant,RingHom.map_det]
  congr 1
  ext i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
    simp [sylvester,coeff_map,apply_ite φ]

theorem sylvester_identity [Nontrivial R] {f g w : R[X]} (hm : 0 < m)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hw : w.natDegree < n+m)
    {x : Fin (n+m) → R} (hx : (sylvester f g m n).mulVec x = fun i => w.coeff i.val) :
    polyVec (x ∘ Fin.castAdd m) * f + polyVec (x ∘ Fin.natAdd n) * g = w := by
  ext i
  by_cases hi : i < n+m
  · exact (sylvester_action hf hg x ⟨i,hi⟩).symm.trans (congrFun hx ⟨i,hi⟩)
  · rw [coeff_eq_zero_of_natDegree_lt _,coeff_eq_zero_of_natDegree_lt (by omega :
      w.natDegree < i)]
    refine lt_of_lt_of_le ((natDegree_add_le ..).trans_lt (max_lt ?_ ?_)) (le_of_not_gt hi)
    · by_cases hn : n = 0
      · subst n
        simp [polyVec,hm]
      · exact natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le (polyVec_lt
          (by omega : 0 < n) _) hf)
    · refine lt_of_lt_of_eq ?_ (Nat.add_comm m n)
      exact natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le (polyVec_lt hm _) hg)

theorem resultant_ne [IsDomain R] {f g : R[X]} (hm : 0 < m) (hf : f.natDegree = m)
    (hg : g.natDegree ≤ n) (hc : IsCoprime f g) : resultant f g m n ≠ 0 := by
  intro h
  obtain ⟨x,hx,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have ht := sylvester_identity hm hf.le hg (w := 0) (by simp; omega) (x := x)
    (by rw [h0]; ext; simp)
  have hb : polyVec (x ∘ Fin.natAdd n) = 0 := by
    by_contra hne
    have hdiv : f ∣ polyVec (x ∘ Fin.natAdd n) := by
      apply hc.dvd_of_dvd_mul_right
      rw [eq_neg_of_add_eq_zero_right ht]
      exact dvd_neg.mpr (dvd_mul_left ..)
    exact (polyVec_lt hm _).not_ge (hf ▸ natDegree_le_of_dvd hdiv hne)
  rw [hb,zero_mul,add_zero] at ht
  have hn : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hf; omega
  have ha := (mul_eq_zero.mp ht).resolve_right hn
  apply hx
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [ha,coeff_zero,Function.comp_apply,Pi.zero_apply]
      using (polyVec_coeff (x ∘ Fin.castAdd m) j).symm
  · simpa only [hb,coeff_zero,Function.comp_apply,Pi.zero_apply]
      using (polyVec_coeff (x ∘ Fin.natAdd n) j).symm

theorem resultant_identity [Nontrivial R] {f g : R[X]} (hm : 0 < m)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    ∃ u v : R[X], u * f + v * g = C (resultant f g m n) := by
  let A := sylvester f g m n
  let y : Fin (n+m) → R := fun i => (1 : R[X]).coeff i.val
  let x := A.adjugate.mulVec y
  refine ⟨_, _, sylvester_identity hm hf hg (by rw [natDegree_C]; omega) (x := x) ?_⟩
  change A.mulVec (A.adjugate.mulVec y) = _
  rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  ext i
  simp [y,coeff_one,coeff_C,smul_eq_mul,resultant,A]

end PolySieve

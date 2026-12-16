import PolySieve.BoxUpper
import PolySieve.BoxLower

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open RadicalSieve

theorem reindex {ι : Type} (S : Finset ι) (b : ι → ℕ) (M M' : ℤ)
    (N : ℕ) (z : ℤ → ℂ) :
    ∃ w : ℤ → ℂ, energy M' N w = energy M N z ∧
      familySum S b M' N w = familySum S b M N z := by
  let w := fun n => z (M+(n-M'))
  have he : RadicalSieve.coeff M' w = RadicalSieve.coeff M z := by
    funext j
    simp [RadicalSieve.coeff,w]
  refine ⟨w,by rw [energy,he,energy],?_⟩
  rw [nodes_sum,nodes_sum]
  simp_rw [signal_norm,he]

/-- Restricting shifts to positive integers leaves the set of ratios unchanged. -/
theorem box_definition (h l : ℕ) (Q : ℝ) (N : ℕ) :
    boxDelta h l Q N =
    sSup {v | ∃ (M : ℤ) (z : ℤ → ℂ), 0 < M ∧ 0 < energy M N z ∧
      v = (∑ x ∈ box l Q, modulusSum M N z ((∏ i, x i)^h+1))/energy M N z} := by
  unfold boxDelta best
  congr 1
  ext v
  constructor
  · rintro ⟨M,z,he,rfl⟩
    obtain ⟨w,hw,h⟩ := reindex (box l Q) (productModulus h) M 1 N z
    refine ⟨1,w,zero_lt_one,hw.symm ▸ he,?_⟩
    rw [hw,← h]; rfl
  · rintro ⟨M,z,_,he,rfl⟩
    exact ⟨M,z,he,rfl⟩

theorem mainTerm_box (h l : ℕ) (Q : ℝ) (N : ℕ) :
    mainTerm h (Q^l) N = (N:ℝ)+Q^(2*l)*(N:ℝ)^(1-1/(h:ℝ)) := by
  rw [mainTerm,mul_comm 2 l,pow_mul]

/-- Theorem 4. Multiplicity and the left inequality are independent of V and W. -/
theorem theorem_four (V : TwoDimVojtaReduction) (W : CurveIntegralParametrisation)
    {h l : ℕ} (hh : 2 ≤ h) (hl : 1 ≤ l) {ε : ℝ} (he : 0 < ε) :
    ∃ A B K : ℝ, 0 < A ∧ 0 < B ∧ 0 < K ∧ ∀ Q : ℝ, 2 ≤ Q →
      (rStar h l Q:ℝ) ≤ K*Q^ε ∧
      ∀ N : ℕ, Q^(h*l+l) ≤ (N:ℝ) →
        A*((N:ℝ)+Q^(2*l)*(N:ℝ)^(1-1/(h:ℝ))) ≤ boxDelta h l Q N ∧
        boxDelta h l Q N ≤ B*Q^ε*((N:ℝ)+Q^(2*l)*(N:ℝ)^(1-1/(h:ℝ))) := by
  obtain ⟨A,hA,hlo⟩ := box_lower hl
  obtain ⟨B,hB,hup⟩ := box_upper V W hh hl he
  obtain ⟨K,hK,hk⟩ := multiplicity hl he
  have h1 : 1 ≤ h := by omega
  refine ⟨A,B,K,hA,hB,hK,?_⟩
  intro Q hq
  refine ⟨hk h h1 Q hq,?_⟩
  intro N hn
  rw [← mainTerm_box]
  exact ⟨hlo h h1 Q hq N hn,hup Q hq N hn⟩

end PolySieve

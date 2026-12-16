import PolySieve.Inputs
import PolySieve.Dyadic

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open Filter RadicalSieve

variable {f : ℤ[X]} {P D N R θ δ K : ℝ} {t : Finset (Node ℕ)}

theorem numerator_unique {c : CriticalData f} (hp : 0 < P)
    (hn : P^(f.natDegree+1) ≤ N) (hd : D < P) (hg : Regular c D P)
    (ht : t ⊆ nodes (inputs f P) (modulus f))
    (ha : ∀ i ∈ t, OnArc θ (1/N) (position (modulus f) i))
    (hl : ∀ i ∈ t, P/2 < (i.1 : ℝ)) :
    Set.InjOn (fun i : Node ℕ => (i.1 : ℤ)) (↑t : Set (Node ℕ)) := by
  intro i hi j hj he
  have e : i.1 = j.1 := Int.ofNat_inj.mp he
  obtain ⟨_,hq,hv⟩ := (mem_inputs hp.le).mp (Finset.mem_sigma.mp (ht hi)).1
  have h := (hg (i.1 : ℤ) (by simpa only [Int.cast_natCast] using hl _ hi)
    (by simpa only [Int.cast_natCast] using hq)).1
  have h' : (modulus f i.1 : ℝ) < N := by
    rw [modulus_val hv]
    refine h.trans_lt ((mul_lt_mul_of_pos_right hd (pow_pos hp _)).trans_le ?_)
    rwa [← pow_succ']
  apply Sigma.ext e
  apply heq_of_eq
  apply unique_in_arc (modulus_pos hv) h' (ha _ hi)
  rw [e]
  exact ha _ hj

def LocalBound (f : ℤ[X]) (δ K P : ℝ) : Prop :=
  ∀ N R θ : ℝ, P^(f.natDegree+1) ≤ N → 1 ≤ R → P^(2*f.natDegree) ≤ R^f.natDegree*N →
    ∀ t ⊆ nodes (inputs f P) (modulus f),
    (∀ i ∈ t, OnArc θ (1/N) (position (modulus f) i)) →
    (∀ i ∈ t, P/2 < (i.1 : ℝ)) → (t.card : ℝ) ≤ K*P^δ*R

theorem eventually_local (V : TwoDimVojtaReduction) (W : CurveIntegralParametrisation)
    (hf : 2 ≤ f.natDegree) (hδ : 0 < δ) (hu : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ P in atTop, LocalBound f δ K P := by
  obtain ⟨K,hk,hdy⟩ := dyadic_bound V W (Node ℕ) hf hδ hu
  obtain ⟨c⟩ := critical_values f hf
  obtain ⟨D,hd,hg⟩ := eventual_regular hf c
  refine ⟨K,hk,?_⟩
  filter_upwards [hdy,hg,eventually_gt_atTop D] with P h hreg hP
  have hp : 0 < P := by linarith
  intro N R θ hn hr hs t ht ha hl
  refine h N R θ hn hr hs t _ (fun i => i.2)
    (numerator_unique hp hn hP hreg ht ha hl) ?_
  intro i hi
  obtain ⟨hq,har⟩ := Finset.mem_sigma.mp (ht hi)
  obtain ⟨_,hu',hv⟩ := (mem_inputs hp.le).mp hq
  simp only [Int.cast_natCast]
  refine ⟨hl _ hi,hu',hv,?_,?_⟩
  · rw [← modulus_eq hv,Int.gcd_natCast_natCast,Nat.gcd_comm]
    exact (Finset.mem_filter.mp har).2
  · rw [← modulus_val hv]
    change |position (modulus f) i-θ| ≤ 1/N
    have he := ha i hi
    exact abs_le.mpr ⟨by linarith [he.1,he.2],by linarith [he.2]⟩

end PolySieve

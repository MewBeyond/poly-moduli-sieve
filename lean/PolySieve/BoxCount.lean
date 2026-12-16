import PolySieve.Height
import PolySieve.Projection

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve

variable {α : Type} {f : ℤ[X]} {r : ℕ}

/-- Cost of a bounded shear. -/
theorem shear_size {s : ℕ} (hs : s ≤ r+1) {u v : ℤ} {Z : ℝ}
    (hu : (u.natAbs : ℝ) ≤ Z) (hv : (v.natAbs : ℝ) ≤ Z) :
    ((u+s*v : ℤ).natAbs : ℝ) ≤ ((r : ℝ)+2)*Z := by
  have hz := (Nat.cast_nonneg _).trans hu
  rw [cast_abs,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [cast_abs] at hu hv
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  have hs' : (s : ℝ) ≤ (r : ℝ)+1 := by exact_mod_cast hs
  exact (add_le_add hu (mul_le_mul hs' hv (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem count_on_equation (W : CurveIntegralParametrisation) (hf : 2 ≤ f.natDegree)
    (r : ℕ) {B η : ℝ} (hB : 1 ≤ B) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ X₀ R : ℝ, 2 ≤ X₀ → (r : ℝ)+2 ≤ X₀ → 1 ≤ R →
      ∀ A B' c : ℤ, A.gcd B' = 1 →
      ∀ P : Bi ℚ, P ≠ 0 → DegreeLE P r →
      ∀ (s : Finset α) (q u v : α → ℤ), Set.InjOn q (↑s : Set α) →
      (∀ i ∈ s, f.eval (q i) = A*u i+B'*v i+c ∧ Incident P (u i,v i) ∧
       ((q i).natAbs : ℝ) ≤ X₀ ∧ InRange (X₀^B) (X₀^B) (u i,v i) ∧
         InRange (R^f.natDegree) (R^f.natDegree) (u i,v i)) →
      (s.card : ℝ) ≤ K*X₀^η*R := by
  classical
  have hk : 1 ≤ f.natDegree := by omega
  obtain ⟨K,hK,hb⟩ := projected_count W hk (Nat.succ_pos (f.natDegree*r))
    (show 0 < B+1 by linarith) hη
  refine ⟨K*((r : ℝ)+2),by positivity,?_⟩
  intro X₀ R hx hr hR A B' c hab P hp hd s q u v hi hs
  obtain ⟨t,ht,d,hd',H,hw,he,hh⟩ := change_coordinates hk hp hd c hab
  let z := fun i => (q i,u i+t*v i)
  have h0 : 0 < X₀ := by linarith
  have ht' : 1 ≤ (r : ℝ)+2 := by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have h := hb X₀ (((r : ℝ)+2)*R) hx (one_le_mul_of_one_le_of_one_le ht' hR)
    d H (hd'.trans (Nat.le_succ _)) hw he (s.image z) (by
      intro w hw'
      obtain ⟨i,him,rfl⟩ := Finset.mem_image.mp hw'
      obtain ⟨hf',hp',hq,⟨hu,hv⟩,ha,hb'⟩ := hs i him
      refine ⟨⟨hq.trans ?_,(shear_size ht hu hv).trans ?_⟩,
        hh _ _ _ hf' hp',(shear_size ht ha hb').trans ?_⟩
      · exact Real.self_le_rpow_of_one_le (by linarith) (by linarith)
      · rw [Real.rpow_add h0,Real.rpow_one,mul_comm]
        exact mul_le_mul_of_nonneg_left hr (by positivity)
      · rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ ht' (Nat.ne_of_gt hk))
          (pow_nonneg (zero_le_one.trans hR) _))
  rw [Finset.image_image] at h
  change ((s.image q).card : ℝ) ≤ _ at h
  rw [Finset.card_image_of_injOn hi] at h
  exact h.trans_eq (by ring)

/-- Uniform in the lattice, the location of a subrectangle, and the set of hits. -/
def BoxBound (α : Type) {f : ℤ[X]} (c : CriticalData f) (B ξ η K P : ℝ) : Prop :=
  ∀ (A A' b : ℤ) (U V R H : ℝ), A.gcd A' = 1 → 1 ≤ H →
    |(A : ℝ)| ≤ H → |(A' : ℝ)| ≤ H → |(b : ℝ)| ≤ H →
    magnitude c.D * H ^ c.D.natDegree ≤ P^B →
    1 ≤ U → 1 ≤ V → 1 ≤ R → U ≤ P^B → V ≤ P^B → U ≤ R^f.natDegree → V ≤ R^f.natDegree →
    ∀ (s : Finset α) (q u v : α → ℤ), Set.InjOn q (↑s : Set α) →
    (∀ i ∈ s, f.eval (q i) = A*u i+A'*v i+b ∧
      c.D.eval (f.eval (q i)) ≠ 0 ∧ ((q i).natAbs : ℝ) ≤ P ∧
      InRange U V (u i,v i) ∧
      c.loss * (U*V*P^ξ) < |(((derivative f).eval (q i) : ℤ) : ℝ)|) →
    (s.card : ℝ) ≤ K*P^η*R

open Filter in
theorem eventual_box (V : TwoDimVojtaReduction) (W : CurveIntegralParametrisation)
    (α : Type) {f : ℤ[X]} (hf : 2 ≤ f.natDegree) (c : CriticalData f)
    {B ξ η : ℝ} (hB : 1 ≤ B) (hξ : 0 < ξ) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ P in atTop, BoxBound α c B ξ η K P := by
  obtain ⟨r,hr⟩ := V c.D.natDegree c.degree B ξ hB hξ
  obtain ⟨K,hK,hk⟩ := count_on_equation (α := α) W hf r hB hη
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ),eventually_ge_atTop ((r : ℝ)+2)] with P hp hl
  intro A A' b U Z R H hab hH ha ha' hb hh hu hz hR hup hzp hur hzr s q u v hi hs
  have hp' : 0 < P := by linarith
  have hR' : 0 < R := by linarith
  rcases s.eq_empty_or_nonempty with e|⟨i,hi'⟩
  · rw [e,Finset.card_empty,Nat.cast_zero]; positivity
  have hn : testPoly c.D A A' b ≠ 0 := by
    intro e
    obtain ⟨he,hj,_⟩ := hs i hi'
    apply hj
    rw [he,← test_eval,e,evalEval_zero]
  obtain ⟨G,hg,hd,hpoint⟩ := hr P U Z hp hu hz hup hzp (testPoly c.D A A' b) ∅
    hn (test_degree _ _ _ _) (fun i j => (test_height c.D ha ha' hb hH i j).trans hh)
    (by
      simp only [PrimeBudget,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,
        true_and,Finset.prod_empty,Nat.cast_one]
      exact Real.one_le_rpow (by linarith) (by linarith))
  refine hk P R hp hl hR A A' b hab G hg hd s q u v hi ?_
  intro j hj'
  obtain ⟨he,hj,hq,hbox,hloss⟩ := hs j hj'
  exact ⟨he,hpoint _ (test_hit c hab he hj hbox hloss),hq,
    ⟨hbox.1.trans hup,hbox.2.trans hzp⟩,hbox.1.trans hur,hbox.2.trans hzr⟩

end PolySieve

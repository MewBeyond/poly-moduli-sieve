import PolySieve.Pullback
import Radical.Base
import ModularBoxes.RootDistance
import Mathlib.Analysis.Polynomial.Basic

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open Filter Topology

variable {f : ℤ[X]}

theorem lead_limit (hf : 0 < f.natDegree) :
    Tendsto (fun x : ℝ => eval x (overField ℝ f)/x^f.natDegree) atTop
      (𝓝 (f.leadingCoeff : ℝ)) := by
  have hn : overField ℝ f ≠ 0 := nonzero_deg (by rw [degree_over]; exact hf)
  have h := div_tendsto_leadingCoeff_div_of_degree_eq (overField ℝ f)
    (X^f.natDegree) (by rw [degree_eq_natDegree hn,degree_over,degree_X_pow])
  simpa only [eval_pow,eval_X,lead_over,leadingCoeff_X_pow,div_one] using h

theorem growth_abs (hf : 0 < f.natDegree) :
    ∀ᶠ x : ℝ in atTop, x^f.natDegree ≤ 2*|eval x (overField ℝ f)| ∧
        |eval x (overField ℝ f)| ≤ (|(f.leadingCoeff : ℝ)|+1)*x^f.natDegree := by
  have h1 := RadicalSieve.one_le_abs_int (leadingCoeff_ne_zero.mpr (nonzero_deg hf))
  have h := (lead_limit hf).abs
  filter_upwards [eventually_gt_atTop 0,
    h.eventually_const_lt (show 1/2 < |(f.leadingCoeff : ℝ)| by linarith),
    h.eventually_lt_const (lt_add_one _)] with x hx hl hu
  simp only [abs_div,abs_of_pos (pow_pos hx _)] at hl hu
  exact ⟨by linarith [(lt_div_iff₀ (pow_pos hx f.natDegree)).mp hl],
    ((div_lt_iff₀ (pow_pos hx _)).mp hu).le⟩

theorem growth_pos (hf : 0 < f.natDegree) (hp : 0 < f.leadingCoeff) :
    ∀ᶠ x : ℝ in atTop, x^f.natDegree ≤ 2*eval x (overField ℝ f) := by
  have h1 : 1 ≤ (f.leadingCoeff : ℝ) := by exact_mod_cast (show 1 ≤ f.leadingCoeff by omega)
  filter_upwards [eventually_gt_atTop 0,
    (lead_limit hf).eventually_const_lt (show 1/2 < (f.leadingCoeff : ℝ) by linarith)]
    with x hx h
  linarith [(lt_div_iff₀ (pow_pos hx f.natDegree)).mp h]

def Regular (c : CriticalData f) (D P : ℝ) : Prop :=
  ∀ q : ℤ, P/2 < (q : ℝ) → (q : ℝ) ≤ P →
    ((f.eval q : ℤ) : ℝ) ≤ D*P^f.natDegree ∧ c.D.eval (f.eval q) ≠ 0 ∧
    P^(f.natDegree-1) ≤ D*|(((derivative f).eval q : ℤ) : ℝ)|

theorem eventual_regular (hf : 2 ≤ f.natDegree) (c : CriticalData f) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ P in atTop, Regular c D P := by
  have h0 : 0 < f.natDegree := by omega
  have hd := deg_deriv h0
  have hj : 0 < (derivative f).natDegree := by omega
  have hn : overField ℝ (c.D.comp f) ≠ 0 := nonzero_deg (by
    rw [degree_over,natDegree_comp]; exact Nat.mul_pos c.degree h0)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (((growth_abs h0).and (growth_abs hj)).and
    (eventually_no_roots _ hn))
  let D := max (|(f.leadingCoeff : ℝ)|+1) (2^(f.natDegree-1)*2)
  refine ⟨D,le_trans (le_add_of_nonneg_left (abs_nonneg _)) (le_max_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop (2*t),eventually_ge_atTop 0] with P ht' hp
  intro q hl hu
  have hq : (0:ℝ) ≤ q := by linarith
  obtain ⟨⟨⟨_,h⟩,⟨hd',_⟩⟩,he⟩ := ht (q : ℝ) (by linarith)
  rw [eval_over] at h
  rw [hd,eval_over] at hd'
  rw [IsRoot.def,eval_over,eval_comp,Int.cast_eq_zero] at he
  refine ⟨(le_abs_self _).trans (h.trans ?_),he,?_⟩
  · exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hq hu _) (by positivity)
      (by unfold D; positivity)
  calc
    _ ≤ (2*(q : ℝ))^(f.natDegree-1) := pow_le_pow_left₀ hp (by linarith) _
    _ ≤ (2:ℝ)^(f.natDegree-1)*(2*|(((derivative f).eval q : ℤ) : ℝ)|) := by
        rw [mul_pow]; gcongr
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _)

end PolySieve

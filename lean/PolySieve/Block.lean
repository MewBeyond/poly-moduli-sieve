import PolySieve.Growth
import PolySieve.BoxCount
import PolySieve.Lattice
import PolySieve.Scale

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open Filter

variable {α : Type} {f : ℤ[X]} {P D C₀ R ξ K : ℝ}
  {s : Finset α} {q : α → ℤ}

theorem repeated_value (hf : 0 < f.natDegree) (hi : Set.InjOn q (↑s : Set α))
    {b : ℤ} (he : ∀ i ∈ s, f.eval (q i) = b) : s.card ≤ f.natDegree := by
  have hd : (f - C b).natDegree = f.natDegree := natDegree_sub_C
  have hn : f - C b ≠ 0 := nonzero_deg (hd.symm ▸ hf)
  refine (Finset.card_le_card_of_injOn (t := (f-C b).roots.toFinset) q ?_ hi).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq hd))
  intro i his
  rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots hn,IsRoot.def,eval_sub,eval_C,he i his,
    sub_self]

def heightExp (f g : ℤ[X]) : ℝ := ((2*f.natDegree+1)*g.natDegree+1 : ℕ)

theorem heightExp_ge (f g : ℤ[X]) : 1 ≤ heightExp f g := by
  unfold heightExp; exact_mod_cast Nat.succ_pos _

theorem test_scale {g : ℤ[X]} (hg : 0 < g.natDegree) (hp : 1 ≤ P)
    (hm : magnitude g ≤ P) :
    P^(2*f.natDegree+1) ≤ P^heightExp f g ∧
    magnitude g * (P^(2*f.natDegree+1))^g.natDegree ≤ P^heightExp f g := by
  unfold heightExp
  rw [Real.rpow_natCast]
  constructor
  · exact pow_le_pow_right₀ hp ((Nat.le_mul_of_pos_right _ hg).trans (Nat.le_succ _))
  · rw [pow_succ P ((2*f.natDegree+1)*g.natDegree),pow_mul P (2*f.natDegree+1),mul_comm]
    exact mul_le_mul_of_nonneg_left hm (pow_nonneg (pow_nonneg (zero_le_one.trans hp) _) _)

theorem cut_size (hf : 2 ≤ f.natDegree) (hp : 1 ≤ P)
    (hξ : 0 < ξ) (hu : 2*ξ ≤ 1) :
    1 ≤ P^ξ ∧ (P^ξ)^2 ≤ P^(f.natDegree-1) := by
  refine ⟨Real.one_le_rpow hp hξ.le,?_⟩
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hp),← Real.rpow_natCast P (f.natDegree-1)]
  apply Real.rpow_le_rpow_of_exponent_le hp
  have hh : (1:ℝ) ≤ ↑(f.natDegree-1 : ℕ) := by exact_mod_cast (show 1 ≤ f.natDegree-1 by omega)
  push_cast
  linarith

theorem block_count {c : CriticalData f} (hf : 2 ≤ f.natDegree)
    (hp : 1 ≤ P) (hξ : 0 < ξ) (hu : 2*ξ ≤ 1) (hd : 1 ≤ D) (hc : 1 ≤ C₀)
    (hk : 0 < K) (hr : 1 ≤ R) (hh : 6*C₀^2 ≤ P) (hm : magnitude c.D ≤ P)
    (hs : D*c.loss*(1+3*C₀) < P^ξ) (hg : Regular c D P)
    (hb : BoxBound α c (heightExp f c.D) ξ ξ K P)
    {I J : ℝ} (hi : 1 ≤ I) (hj : 1 ≤ J)
    (ha : I*J ≤ C₀*P^(f.natDegree-1)) (ha' : I*J ≤ C₀*R^f.natDegree)
    {A B : ℤ} (hab : A.gcd B = 1) (hA : |(A : ℝ)| ≤ C₀*P^f.natDegree)
    (hB : |(B : ℝ)| ≤ C₀*P^f.natDegree) (x y : α → ℤ)
    (hqi : Set.InjOn q (↑s : Set α))
    (hz : ∀ i ∈ s, P/2 < (q i : ℝ) ∧ (q i : ℝ) ≤ P ∧
      f.eval (q i) = A*x i+B*y i ∧ |(x i : ℝ)| ≤ I ∧ |(y i : ℝ)| ≤ J) :
    (s.card : ℝ) ≤ 25*((P^ξ)^2)^2*(K*P^ξ*(2*C₀*R)) := by
  have d0 := zero_lt_one.trans_le hd
  have c0 := zero_lt_one.trans_le hc
  have r0 := zero_lt_one.trans_le hr
  have p0 := zero_lt_one.trans_le hp
  obtain ⟨h1,hs'⟩ := cut_size hf hp hξ hu
  have hl := one_le_pow₀ h1 (n := 2)
  obtain ⟨ht,hT⟩ := scale_height hp hc hh f.natDegree
  obtain ⟨he,he'⟩ := test_scale (f := f) c.degree hp hm
  have ha0 : C₀*P^f.natDegree ≤ P^(2*f.natDegree+1) := by
    linarith [(abs_nonneg _).trans hA]
  obtain ⟨hx,hx'⟩ := small_side hi hj hp hc hf hl ha ha' hr
  obtain ⟨hy,hy'⟩ := small_side hj hi hp hc hf hl (mul_comm J I ▸ ha)
    (mul_comm J I ▸ ha') hr
  have hg' := scale_gap hi hj h1 hs' ha d0 c.loss_pos hs
  apply tile_count x y hi hj hl (fun i his => (hz i his).2.2.2) (by positivity)
  intro a b hax hby t hts hit
  apply hb A B (A*a+B*b) _ _ _ _ hab (one_le_pow₀ hp) (hA.trans ha0) (hB.trans ha0)
    ((translation_size hp hc hi hj ha hA hB hax hby).trans hT) he'
    (width_bounds hi hl).1 (width_bounds hj hl).1
    (one_le_mul_of_one_le_of_one_le (by linarith) hr) (hx.trans (ht.trans he))
    (hy.trans (ht.trans he)) hx' hy' t q (fun i => x i-a) (fun i => y i-b)
    (hqi.mono hts)
  intro i hit'
  obtain ⟨hq,hq',heq,_⟩ := hz i (hts hit')
  obtain ⟨_,hn,hder⟩ := hg _ hq hq'
  refine ⟨by rw [heq]; ring,hn,?_,hit _ hit',?_⟩
  · rw [cast_abs,abs_of_nonneg (by linarith : (0:ℝ) ≤ q i)]; exact hq'
  · exact (mul_lt_mul_iff_right₀ d0).mp (hg'.trans_le hder)

end PolySieve

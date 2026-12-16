import ModularBoxes.Interfaces
import ModularBoxes.Grid

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve

def indices (L : ℝ) := Finset.Icc (-⌈L⌉) ⌈L⌉
def center (I L : ℝ) (j : ℤ) := ⌊j*(I/L)⌋
def width (I L : ℝ) := 1+I/L

variable {I J L : ℝ}

theorem indices_card (hl : 1 ≤ L) : ((indices L).card : ℝ) ≤ 5*L := by
  have hn : 0 ≤ ⌈L⌉ := Int.ceil_nonneg (by linarith)
  have h : ((indices L).card : ℤ) = ⌈L⌉+1- -⌈L⌉ := by
    rw [indices,Int.card_Icc,Int.toNat_of_nonneg (by omega)]
  have h' : ((indices L).card : ℝ) = (⌈L⌉ : ℝ)+1- -(⌈L⌉ : ℝ) := by exact_mod_cast h
  linarith [Int.ceil_lt_add_one L]

theorem width_bounds (hi : 1 ≤ I) (hl : 1 ≤ L) :
    1 ≤ width I L ∧ width I L ≤ 2*I := by
  have hi' : 0 < I := by linarith
  have hl' : 0 < L := by linarith
  unfold width
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith [div_le_self hi'.le hl]⟩

theorem tile (hi : 1 ≤ I) (hl : 1 ≤ L) {x : ℤ} (hx : |(x : ℝ)| ≤ I) :
    ∃ j ∈ indices L, |((x-center I L j : ℤ) : ℝ)| ≤ width I L := by
  have hi' : 0 < I := by linarith
  have hl' : 0 < L := by linarith
  let v := I/L
  have hv : 0 < v := by unfold v; positivity
  have he : L*v = I := mul_div_cancel₀ _ hl'.ne'
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  let t := (x : ℝ)/v
  have ht : -L ≤ t := (le_div_iff₀ hv).mpr (by rw [neg_mul,he]; exact h1)
  have hu : t ≤ L := (div_le_iff₀ hv).mpr (by rwa [he])
  refine ⟨⌊t⌋,Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩
  · rw [← Int.floor_neg]
    exact Int.floor_le_floor ht
  · exact (Int.floor_le_floor hu).trans (Int.floor_le_ceil L)
  · have ha := (le_div_iff₀ hv).mp (Int.floor_le t)
    have hb := (div_lt_iff₀ hv).mp (Int.lt_floor_add_one t)
    rw [add_mul,one_mul] at hb
    rw [Int.cast_sub]
    change |(x : ℝ)-(⌊(⌊t⌋ : ℝ)*v⌋ : ℝ)| ≤ 1+v
    exact abs_le.mpr ⟨by linarith [Int.floor_le ((⌊t⌋ : ℝ)*v)],
      by linarith [Int.lt_floor_add_one ((⌊t⌋ : ℝ)*v)]⟩

theorem center_bound (hi : 1 ≤ I) (hl : 1 ≤ L) {x a : ℤ} (hx : |(x : ℝ)| ≤ I)
    (ha : |((x-a : ℤ) : ℝ)| ≤ width I L) : |(a : ℝ)| ≤ 3*I := by
  rw [Int.cast_sub] at ha
  apply abs_le.mpr
  constructor <;> linarith [(width_bounds hi hl).2,(abs_le.mp hx).1,(abs_le.mp hx).2,
    (abs_le.mp ha).1,(abs_le.mp ha).2]

theorem width_area (hi : 1 ≤ I) (hj : 1 ≤ J) (hl : 1 ≤ L) :
    width I L * width J L ≤ 1+3*(I*J)/L := by
  have i0 : 0 < I := by linarith
  have j0 : 0 < J := by linarith
  have l0 : 0 < L := by linarith
  have h1 : I/L ≤ I*J/L :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right i0.le hj) l0.le
  have h2 : J/L ≤ I*J/L :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left j0.le hi) l0.le
  have h3 : I/L*(J/L) ≤ I*J/L :=
    (mul_le_mul_of_nonneg_left (div_le_self j0.le hl) (by positivity : 0 ≤ I/L)).trans_eq
      (by ring)
  unfold width
  rw [mul_div_assoc]
  linarith

theorem tile_count {α : Type} {s : Finset α} (x y : α → ℤ)
    (hi : 1 ≤ I) (hj : 1 ≤ J) (hl : 1 ≤ L)
    (hs : ∀ i ∈ s, |(x i : ℝ)| ≤ I ∧ |(y i : ℝ)| ≤ J)
    {C₀ : ℝ} (hc : 0 ≤ C₀)
    (hb : ∀ a b : ℤ, |(a : ℝ)| ≤ 3*I → |(b : ℝ)| ≤ 3*J →
      ∀ t ⊆ s, (∀ i ∈ t, InRange (width I L) (width J L) (x i-a,y i-b)) →
       (t.card : ℝ) ≤ C₀) :
    (s.card : ℝ) ≤ 25*L^2*C₀ := by
  classical
  let idx := indices L ×ˢ indices L
  let z := fun (j : Point) (i : α) => (x i-center I L j.1,y i-center J L j.2)
  let T := fun j => s.filter fun i => InRange (width I L) (width J L) (z j i)
  refine (cover_cost idx T s C₀ ?_ ?_).trans ?_
  · intro i his
    obtain ⟨a,ha,ha'⟩ := tile hi hl (hs _ his).1
    obtain ⟨b,hb,hb'⟩ := tile hj hl (hs _ his).2
    refine ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,Finset.mem_filter.mpr ⟨his,?_⟩⟩
    simpa only [InRange,z,cast_abs] using And.intro ha' hb'
  · intro j _
    rcases (T j).eq_empty_or_nonempty with he|⟨i,hit⟩
    · rwa [he,Finset.card_empty,Nat.cast_zero]
    obtain ⟨his,ht⟩ := Finset.mem_filter.mp hit
    refine hb (center I L j.1) (center J L j.2)
      (center_bound hi hl (hs i his).1 ?_) (center_bound hj hl (hs i his).2 ?_)
      (T j) (Finset.filter_subset _ _) (fun _ ht => (Finset.mem_filter.mp ht).2)
    · exact (cast_abs _).symm.trans_le ht.1
    · exact (cast_abs _).symm.trans_le ht.2
  · apply mul_le_mul_of_nonneg_right _ hc
    unfold idx
    rw [Finset.card_product,Nat.cast_mul]
    exact (mul_self_le_mul_self (by positivity) (indices_card hl)).trans_eq (by ring)

end PolySieve

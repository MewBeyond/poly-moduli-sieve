import PolySieve.Cubic
import Mathlib.Data.Fintype.Pi

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


abbrev Tuple (l : ℕ) := Fin l → ℕ

def tuples (l : ℕ) (U : Finset ℕ) : Finset (Tuple l) :=
  Fintype.piFinset (fun _ : Fin l => U)

def box (l : ℕ) (Q : ℝ) : Finset (Tuple l) :=
  tuples l (Finset.Ico ⌈Q⌉₊ ⌈2*Q⌉₊)

def productValue {l : ℕ} (x : Tuple l) := ∏ i, x i

def productModulus {l : ℕ} (h : ℕ) (x : Tuple l) := productValue x ^ h + 1

def boxDelta (h l : ℕ) (Q : ℝ) := best (box l Q) (productModulus h)

def fibre (h l : ℕ) (Q : ℝ) (z : ℤ) :=
  (box l Q).filter fun x => (productModulus h x : ℤ) = z

def rStar (h l : ℕ) (Q : ℝ) : ℕ :=
  (box l Q).sup fun x => (fibre h l Q (productModulus h x)).card

variable {h l : ℕ} {Q : ℝ} {x : Tuple l}

theorem tuples_card (l : ℕ) (U : Finset ℕ) : (tuples l U).card = U.card^l := by
  simp [tuples,Fintype.card_piFinset]

theorem box_iff : x ∈ box l Q ↔ ∀ i, Q ≤ (x i : ℝ) ∧ (x i : ℝ) < 2*Q := by
  simp only [box,tuples,Fintype.mem_piFinset,Finset.mem_Ico,Nat.ceil_le,Nat.lt_ceil]

theorem box_nonempty (l : ℕ) (hq : 2 ≤ Q) : (box l Q).Nonempty := by
  refine ⟨fun _ => ⌈Q⌉₊,box_iff.mpr ?_⟩
  intro _
  exact ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Q)]⟩

theorem product_range (hq : 0 < Q) (hx : x ∈ box l Q) :
    Q^l ≤ (productValue x : ℝ) ∧ (productValue x : ℝ) ≤ (2*Q)^l := by
  have hh := box_iff.mp hx
  rw [productValue,Nat.cast_prod]
  constructor
  · have ht := Finset.prod_le_prod (s := Finset.univ)
      (fun _ _ => hq.le) (fun i _ => (hh i).1)
    simpa using ht
  · have ht := Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => Nat.cast_nonneg (α := ℝ) (x i)) (fun i _ => (hh i).2.le)
    simpa using ht

theorem product_pos (hq : 0 < Q) (hx : x ∈ box l Q) : 0 < productValue x :=
  (Nat.cast_pos (α := ℝ)).mp ((pow_pos hq _).trans_le (product_range hq hx).1)

theorem product_input (h : ℕ) (hq : 2 ≤ Q) (hx : x ∈ box l Q) :
    productValue x ∈ inputs (plusOne h) ((2*Q)^l) := by
  have hp : 0 < Q := by linarith
  exact (mem_inputs (by positivity)).mpr ⟨product_pos hp hx,(product_range hp hx).2,
    by rw [plusOne_eval]; positivity⟩

theorem modulus_inj (hh : 1 ≤ h) (x y : Tuple l) :
    productModulus h x = productModulus h y ↔ productValue x = productValue y := by
  rw [productModulus,productModulus,add_left_inj,Nat.pow_left_inj (by omega)]

theorem rStar_le_of_fibre {B : ℕ}
    (hB : ∀ z : ℤ, (fibre h l Q z).card ≤ B) : rStar h l Q ≤ B :=
  Finset.sup_le fun _ _ => hB _

theorem fibre_le_star (h l : ℕ) (Q : ℝ) (z : ℤ) :
    (fibre h l Q z).card ≤ rStar h l Q := by
  rcases (fibre h l Q z).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨hx',e⟩ := Finset.mem_filter.mp hx
  rw [← e]
  exact Finset.le_sup (f := fun y => (fibre h l Q (productModulus h y)).card) hx'

theorem rStar_exact (h l : ℕ) (hq : 2 ≤ Q) :
    IsGreatest (Set.range (fun z : ℤ => (fibre h l Q z).card)) (rStar h l Q) := by
  obtain ⟨x,_,he⟩ := Finset.exists_mem_eq_sup (box l Q) (box_nonempty l hq)
    (fun y => (fibre h l Q (productModulus h y)).card)
  refine ⟨⟨productModulus h x,he.symm⟩,?_⟩
  rintro _ ⟨z,rfl⟩
  exact fibre_le_star ..

theorem rStar_pos (h l : ℕ) (hq : 2 ≤ Q) : 0 < rStar h l Q := by
  obtain ⟨x,hx⟩ := box_nonempty l hq
  apply lt_of_lt_of_le _ (fibre_le_star h l Q (productModulus h x))
  exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩

end PolySieve

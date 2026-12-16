import PolySieve.StepSize

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


open Filter

def shifted (k : ℕ) (a b r c : ℤ) : ℤ[X] :=
  C a * (C b * X + C r)^k + C c

variable {k : ℕ} {a b c : ℤ} {Q D : ℝ} {f : ℤ[X]}

theorem shifted_degree (k : ℕ) (ha : 0 < a) (hb : 0 < b) (r c : ℤ) :
    (shifted k a b r c).natDegree = k := by
  rw [shifted,natDegree_add_C,natDegree_C_mul ha.ne',natDegree_pow,
    natDegree_add_C,natDegree_C_mul hb.ne',natDegree_X,mul_one]

theorem shifted_lead (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (r c : ℤ) :
    0 < (shifted k a b r c).leadingCoeff := by
  have h1 : (C r).degree < (C b * X).degree := degree_lt_degree (by
    rw [natDegree_C,natDegree_C_mul hb.ne',natDegree_X]; norm_num)
  have h2 : (C c).degree < (C a * (C b * X+C r)^k).degree := degree_lt_degree (by
    rw [natDegree_C,natDegree_C_mul ha.ne',natDegree_pow,natDegree_add_C,
      natDegree_C_mul hb.ne',natDegree_X,mul_one]; exact hk)
  rw [shifted,leadingCoeff_add_of_degree_lt' h2,leadingCoeff_mul,leadingCoeff_C,
    leadingCoeff_pow,leadingCoeff_add_of_degree_lt' h1,leadingCoeff_mul,
    leadingCoeff_C,leadingCoeff_X]
  positivity

theorem shifted_value (k : ℕ) (a b r c x : ℤ) :
    (shifted k a b r c).eval x = a*(b*x+r)^k+c := by
  simp [shifted]

def GoodValues (f : ℤ[X]) (k : ℕ) (D Q : ℝ) : Prop :=
  ∀ q : ℕ, Q/2 < (q:ℝ) → 2 ≤ f.eval (q:ℤ) ∧ Q^k ≤ D*(modulus f q : ℝ)

theorem eventually_good (hk : 1 ≤ k) (hf : f.natDegree = k) (hl : 0 < f.leadingCoeff) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ Q in atTop, GoodValues f k D Q := by
  subst k
  obtain ⟨T,hT⟩ := eventually_atTop.mp (growth_pos hk hl)
  let D : ℝ := 2^f.natDegree*2
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num)
  have hD : 0 < D := by linarith
  refine ⟨D,hd,?_⟩
  filter_upwards [eventually_ge_atTop (2*T),eventually_ge_atTop (2*D)] with Q ht hu
  intro q hq
  have hp : 1 ≤ Q := by linarith
  have hg := hT (q : ℝ) (by linarith)
  rw [← Int.cast_natCast q,eval_over,Int.cast_natCast] at hg
  have h : Q^f.natDegree ≤ D*((f.eval (q:ℤ) : ℤ) : ℝ) := by
    calc
      _ ≤ (2*(q:ℝ))^f.natDegree := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ 2^f.natDegree*(2*((f.eval (q:ℤ) : ℤ) : ℝ)) := by rw [mul_pow]; gcongr
      _ = _ := by unfold D; ring
  have h2 : 2 ≤ f.eval (q:ℤ) := by
    have hb := (hu.trans (le_self_pow₀ hp (Nat.ne_of_gt hk))).trans h
    rw [mul_comm 2 D] at hb
    exact_mod_cast (mul_le_mul_iff_right₀ hD).mp hb
  exact ⟨h2,by rw [modulus_val (by omega)]; exact h⟩

theorem good_input (hq : 2 ≤ Q) (h : GoodValues f k D Q) :
    (inputs f Q).Nonempty := by
  have h0 : 0 ≤ Q := by linarith
  have hl : Q/2 < (⌊Q⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one Q]
  have hp : 0 < ⌊Q⌋₊ := (Nat.cast_pos (α := ℝ)).mp (by linarith)
  exact ⟨⌊Q⌋₊,(mem_inputs h0).mpr ⟨hp,Nat.floor_le h0,by linarith [(h _ hl).1]⟩⟩

theorem input_frequency (hq : 0 ≤ Q) (h : (inputs f Q).Nonempty)
    {N : ℕ} (hn : 0 < N) : (N:ℝ) ≤ delta f Q N := by
  obtain ⟨q,hq'⟩ := h
  exact single_frequency hn hq' (modulus_pos ((mem_inputs hq).mp hq').2.2)

theorem avoiding_step {t : ℝ} (ht : 1 ≤ t) (hb : 0 < b) (hc : c ≠ 0) :
    ∃ d : ℕ, 1 < d ∧ IsCoprime b (d:ℤ) ∧ IsCoprime c (d:ℤ) ∧
      t ≤ (d:ℝ) ∧ (d:ℝ) ≤ (1+2*((b*c).natAbs:ℝ))*t := by
  let v := (b*c).natAbs
  let d := 1+v*⌈t⌉₊
  have hv : 0 < v := Int.natAbs_pos.mpr (mul_ne_zero hb.ne' hc)
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  have ht0 := zero_lt_one.trans_le ht
  have hs : 1 < d := lt_add_of_pos_right _ (Nat.mul_pos hv (Nat.ceil_pos.mpr ht0))
  have h : IsCoprime (b*c) (d:ℤ) := by
    obtain ⟨u,hu⟩ := (Int.dvd_natAbs_self (a := b*c))
    refine ⟨-u*⌈t⌉₊,1,?_⟩
    unfold d v
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_one,hu]
    ring
  refine ⟨d,hs,h.of_isCoprime_of_dvd_left (dvd_mul_right b c),
    h.of_isCoprime_of_dvd_left (dvd_mul_left c b),?_,?_⟩
  · rw [show (d:ℝ) = 1+(v:ℝ)*⌈t⌉₊ by unfold d; push_cast; rfl]
    exact (Nat.le_ceil t).trans ((le_mul_of_one_le_left (Nat.cast_nonneg _) hv').trans
      (le_add_of_nonneg_left zero_le_one))
  · change (d:ℝ) ≤ (1+2*(v:ℝ))*t
    rw [show (d:ℝ) = 1+(v:ℝ)*⌈t⌉₊ by unfold d; push_cast; rfl]
    linarith [mul_le_mul_of_nonneg_left (round_up ht) (Nat.cast_nonneg v)]

end PolySieve

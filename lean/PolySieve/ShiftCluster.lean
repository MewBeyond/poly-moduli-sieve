import PolySieve.Shifted

noncomputable section
open Polynomial ModularBoxes
open scoped Polynomial.Bivariate BigOperators

namespace PolySieve


variable {k d N : ℕ} {a b r c : ℤ} {Q D : ℝ}

theorem shifted_cluster (hk : 1 ≤ k) (hq : 2 ≤ Q) (hn : 0 < N)
    (hD : 0 < D) (hg : GoodValues (shifted k a b r c) k D Q)
    (hd : 1 < d) (hb : IsCoprime b (d:ℤ)) (hc : IsCoprime c (d:ℤ))
    (hs : 16*D*N ≤ (d:ℝ)^k*Q^k) (hl : (d:ℝ) ≤ Q/2) :
    ∃ u : ℝ, 0 ≤ u ∧ Q ≤ 4*d*u ∧
      (N:ℝ)*u^1/4 ≤ delta (shifted k a b r c) Q N := by
  let f := shifted k a b r c
  have hdk : (1:ℤ) < (d:ℤ)^k := one_lt_pow₀ (by exact_mod_cast hd) (by omega)
  obtain ⟨u,hu,hu',hu''⟩ := positive_inverse hdk hc.pow_right
  obtain ⟨s,hr⟩ := affine_class hb r
  obtain ⟨U,hU,hclass⟩ := right_closed_class (show 0 < d by omega) hl s
  refine ⟨U.card,Nat.cast_nonneg _,hU,?_⟩
  have hsub : U ⊆ inputs f Q := by
    intro q hq'
    obtain ⟨hx,hy,_⟩ := hclass q hq'
    have hq1 : 1 ≤ q := by exact_mod_cast (show 1 ≤ (q:ℝ) by linarith)
    have hv : 2 ≤ f.eval (q:ℤ) := (hg q hx).1
    exact (mem_inputs (by linarith)).mpr ⟨hq1,hy,by linarith⟩
  rw [pow_one]
  apply cluster_gain (b := modulus f) (θ := (u:ℝ)/((d:ℤ)^k : ℤ)) hn hsub
  intro q hq'
  obtain ⟨hx,_,hres⟩ := hclass q hq'
  have hval : 2 ≤ f.eval (q:ℤ) := (hg q hx).1
  have hm := modulus_eq (f := f) (q := q) (by linarith)
  have hm' : 2 ≤ modulus f q := by omega
  have hcon : c ≡ (modulus f q : ℤ) [ZMOD (d:ℤ)^k] := by
    rw [hm,Int.modEq_iff_dvd]
    unfold f
    rw [shifted_value,add_sub_cancel_right]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hr _ hres) _) _
  exact rational_hit hn hm' hu hu'.le (hu''.trans (hcon.mul_left u))
    (hit_scale hD (hg q hx).2 hs)

def shiftCost (b c : ℤ) (D : ℝ) : ℝ :=
  1+4*(4*(16*D*(1+2*((b*c).natAbs:ℝ))))

theorem shifted_good_lower (hk : 1 ≤ k) (hb : 0 < b) (hc : c ≠ 0)
    (hq : 2 ≤ Q) (hn : Q^(k+1) ≤ (N:ℝ))
    (hD : 1 ≤ D) (hg : GoodValues (shifted k a b r c) k D Q) :
    mainTerm k Q N ≤ shiftCost b c D * delta (shifted k a b r c) Q N := by
  have h1 : 1 ≤ Q := by linarith
  have hp := zero_lt_one.trans_le h1
  have hN := length_pos h1 hn
  have hn' : (0:ℝ) < N := by exact_mod_cast hN
  have h0 := zero_lt_one.trans_le hD
  have ht := target_ge hD h1 ((pow_le_pow_right₀ h1 (Nat.le_succ k)).trans hn)
  obtain ⟨d,hd,hb',hc',hl,hu⟩ := avoiding_step ht hb hc
  obtain ⟨h,he⟩ := target_bounds hk hD hp hn' (by positivity) hl hu
  have hs := input_frequency hp.le (good_input hq hg) hN
  have hg' := lower_from_steps 1 (show (0:ℝ) < d by exact_mod_cast (show 0 < d by omega))
    (by positivity) (extra_nonneg k Q hn'.le) hn'.le hs he
    (shifted_cluster hk hq hN h0 hg hd hb' hc' h)
  rw [mainTerm_eq _ _ hn']
  simpa only [pow_one] using hg'

theorem bounded_Q_lower {f : ℤ[X]} (k : ℕ) {Q₀ : ℝ}
    (hq : 0 ≤ Q) (hn : 0 < N) (hp : (inputs f Q).Nonempty) (h : Q ≤ Q₀) :
    mainTerm k Q N ≤ (1+Q₀^2)*delta f Q N := by
  have hs := input_frequency hq hp hn
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have ht : extra k Q N ≤ Q₀^2 :=
    (div_le_self (sq_nonneg _) (Real.one_le_rpow hn' (by positivity))).trans
      (pow_le_pow_left₀ hq h _)
  rw [mainTerm_eq _ _ (zero_lt_one.trans_le hn'),mul_comm]
  exact mul_le_mul (by linarith) hs (Nat.cast_nonneg _) (by positivity)

end PolySieve

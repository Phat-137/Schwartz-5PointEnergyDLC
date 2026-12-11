import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Polys
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.KernelPolys
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Infinite coefficient and moment tails on the endpoint chart

The sequence 2(1-rd)^n + 4(1+rd(1/2-d))^n - 6 is discretely convex
and starts at zero. Its quotient by n increases, while n(1/2+d)^(n-1)
decreases after a checked order. These facts propagate one finite lower
bound to all later coefficients.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open FivePointMonotone.PhaseDiagram.Domain Fixed Set
noncomputable section

lemma powerSum_le {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (n : ℕ) :
    powerSum n u v ≤ (n:ℝ)*u^(n-1) := by
  unfold powerSum
  calc
    _ ≤ ∑ _j ∈ Finset.range n, u^(n-1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvu j)
        (pow_nonneg (hv.trans hvu) (n-1-j))
      rw [← pow_add, Nat.sub_add_cancel (by have := Finset.mem_range.mp hj; omega)] at hp
      exact hp
    _ = _ := by simp

lemma scaled_k_lower {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hab : r*d < 1/2-d) (n : ℕ) (hn : 2 ≤ n) :
    -(3*(n:ℝ)*(1/2+d)^(n-1))/(1/2-d-r*d) ≤ scaled_k r d n := by
  let a := r*d
  let b := 1/2-d
  have ha : 0 ≤ a := mul_nonneg hr hd
  have hb : 0 ≤ b := ha.trans hab.le
  have hb' : b ≤ 1/2 := by dsimp [b]; linarith only [hd]
  have ha' : a ≤ 1/2 := hab.le.trans hb'
  have hsq : 2*a^2 ≤ 1-a := by nlinarith [mul_nonneg (sub_nonneg.mpr ha') (by linarith : 0 ≤ 2*a+2)]
  have hfactor : 2*r^2*d ≤ r := by
    have h := mul_nonneg hr (sub_nonneg.mpr ha')
    dsimp [a] at h
    nlinarith only [h]
  have hlead : 0 ≤ r*(1-a)^(n-1)-2*r^2*d*(2*a^2)^(n-1) := by
    have hp := mul_le_mul hfactor (pow_le_pow_left₀ (by positivity) hsq (n-1))
      (by positivity : 0 ≤ (2*a^2)^(n-1)) hr
    exact sub_nonneg.mpr hp
  have hv : 0 ≤ 1-b := by linarith only [hb']
  have hB : 2*b^2 ≤ 1-b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb') (by linarith : 0 ≤ 2*b+2)]
  have hc : 0 ≤ 2*b^2*(3-2*d) := by
    have : d ≤ 1/2 := by dsimp [b] at hb; linarith only [hb]
    exact mul_nonneg (by positivity) (by linarith)
  have hc' : 2*b^2*(3-2*d) ≤ 3*(1-b) := by
    have hsqb : 2*b^2 ≤ 1/2 := by nlinarith
    have hd' : 3-2*d ≤ 3 := by linarith only [hd]
    have hprod := mul_le_mul hsqb hd' (by dsimp [b] at hb; linarith only [hb] : 0 ≤ 3-2*d)
      (by norm_num : (0:ℝ) ≤ 1/2)
    linarith only [hprod,hb']
  have hs := powerSum_le (by positivity : 0 ≤ 2*b^2) hB (n-1)
  have hterm := mul_le_mul_of_nonneg_left hs hc
  have hterm' := mul_le_mul_of_nonneg_right hc'
    (mul_nonneg (Nat.cast_nonneg (n-1)) (pow_nonneg hv (n-1-1)))
  have hp : (1-b)^(n-1-1)*(1-b) = (1-b)^(n-1) := by
    rw [← pow_succ]; congr 1; omega
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hterm'
  have hterm'' : 2*b^2*(3-2*d)*powerSum (n-1) (1-b) (2*b^2) ≤
      3*((n:ℝ)-1)*(1-b)^(n-1) := by
    calc
      _ ≤ 3*(1-b)*((n:ℝ)-1)*(1-b)^(n-1-1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hterm
        simpa only [mul_assoc] using hterm.trans hterm'
      _ = _ := by rw [← hp]; ring
  have hfirst := mul_le_mul_of_nonneg_right (by linarith only [hb'] : 2*b ≤ 1)
    (pow_nonneg hv (n-1))
  have hnum : -(3*(n:ℝ)*(1-b)^(n-1)) ≤
      r*(1-a)^(n-1)-2*r^2*d*(2*a^2)^(n-1)-
      (2*b*(1-b)^(n-1)+2*b^2*(3-2*d)*powerSum (n-1) (1-b) (2*b^2)) := by
    nlinarith only [hlead,hterm'',hfirst,pow_nonneg hv (n-1)]
  have hh := div_le_div_of_nonneg_right hnum (sub_pos.mpr hab).le
  simpa only [scaled_k, a, b, show 1-(1/2-d) = (1/2:ℝ)+d by ring] using hh

/-- Convex sequences starting at zero have increasing quotients by their index. -/
lemma convex_sequence_average {f : ℕ → ℝ} (h0 : f 0 = 0)
    (hc : ∀ n, 0 ≤ f (n+2)-2*f (n+1)+f n) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) : (n:ℝ)*f m ≤ (m:ℝ)*f n := by
  have hs (k : ℕ) : 0 ≤ (k:ℝ)*f (k+1)-(k+1:ℕ)*f k := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have h := mul_nonneg (show (0:ℝ) ≤ k+1 by positivity) (hc k)
      push_cast at *
      linarith only [h,ih]
  induction n,hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h₁ := mul_nonneg (show (0:ℝ) ≤ m by positivity) (hs n)
    have h₂ := mul_nonneg (show (0:ℝ) ≤ n+1 by positivity) (sub_nonneg.mpr ih)
    have h₃ : 0 ≤ (n:ℝ)*((m:ℝ)*f (n+1)-(n+1:ℕ)*f m) := by
      push_cast at *
      nlinarith only [h₁,h₂]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h₃ hn')

lemma lower_mom_grow {r d : ℝ} (hu : 0 ≤ 1-r*d) (hz : 0 ≤ 1+r*d*(1/2-d))
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (n:ℝ)*(d^2*lower_mom r d m) ≤ (m:ℝ)*(d^2*lower_mom r d n) := by
  simp_rw [lower_mom_identity]
  apply convex_sequence_average (by norm_num) _ hm hmn
  intro k
  have h₁ := mul_nonneg (sq_nonneg (1-r*d-1)) (pow_nonneg hu k)
  have h₂ := mul_nonneg (sq_nonneg (1+r*d*(1/2-d)-1)) (pow_nonneg hz k)
  simp only [pow_add, pow_one]
  nlinarith only [h₁,h₂]

lemma index_power_decrease {v : ℝ} (hv : 0 ≤ v) {m n : ℕ} (hm : 1 ≤ m)
    (hstep : v*((m:ℝ)+1) ≤ m) (hmn : m ≤ n) :
    (n:ℝ)*v^(n-1) ≤ (m:ℝ)*v^(m-1) := by
  have hv' : v ≤ 1 := by nlinarith [show (0:ℝ) ≤ m by positivity]
  induction n,hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    apply le_trans _ ih
    have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hn
    have h := mul_nonneg (sub_nonneg.mpr hmn') (sub_nonneg.mpr hv')
    have hstep' : v*((n:ℝ)+1) ≤ n := by nlinarith only [h,hstep]
    have hp : v^n = v^(n-1)*v := by rw [← pow_succ]; congr 1; omega
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hp, mul_assoc,
      mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right hstep' (pow_nonneg hv (n-1))

lemma moment_tail {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hab : r*d < 1/2-d)
    {m n : ℕ} (hm : 1 ≤ m) (hs : 0 < lower_mom r d m) (hmn : m ≤ n) :
    0 < shiftedMoment n (r*d,1/2-d) := by
  have ha := mul_nonneg hr hd.le
  have hb : 0 < 1/2-d := ha.trans_lt hab
  have h := lower_mom_grow (by linarith : 0 ≤ 1-r*d)
    (by positivity : 0 ≤ 1+r*d*(1/2-d)) hm hmn
  have hp : 0 < (n:ℝ)*(d^2*lower_mom r d m) :=
    mul_pos (by exact_mod_cast (show 0 < n by omega)) (mul_pos (sq_pos_of_pos hd) hs)
  exact (pos_of_mul_pos_right (hp.trans_le h) (Nat.cast_nonneg _)).trans_le
    (lower_mom_le hd.le n (hm.trans hmn))

lemma coeff_tail {r d q : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hq : 0 ≤ q)
    (hab : r*d < 1/2-d) {m n : ℕ} (hm : 2 ≤ m)
    (hs : 0 < lower_mom r d m - 3*q*m*m*(1/2+d)^(m-1)/(1/2-d-r*d))
    (hv : (1/2+d)*((m:ℝ)+1) ≤ m) (hmn : m ≤ n) :
    0 < coeff n (r*d,1/2-d) (q*d) := by
  have ha := mul_nonneg hr hd.le
  have hb : 0 < 1/2-d := ha.trans_lt hab
  have hgap : 0 < 1/2-d-r*d := sub_pos.mpr hab
  have hn : 2 ≤ n := hm.trans hmn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have grow := lower_mom_grow (by linarith : 0 ≤ 1-r*d)
    (by positivity : 0 ≤ 1+r*d*(1/2-d)) (by omega : 1 ≤ m) hmn
  have dec := index_power_decrease (by linarith : 0 ≤ 1/2+d) (by omega : 1 ≤ m) hv hmn
  have hs' : 0 < (n:ℝ)*d^2*(lower_mom r d m -
      3*q*m*m*(1/2+d)^(m-1)/(1/2-d-r*d)) :=
    mul_pos (mul_pos hn' (sq_pos_of_pos hd)) hs
  have hdec := mul_nonneg (show 0 ≤ 3*q*(m:ℝ)*(n:ℝ)*d^2/(1/2-d-r*d) by positivity)
    (sub_nonneg.mpr dec)
  have hpos : 0 < lower_mom r d n - 3*q*n*n*(1/2+d)^(n-1)/(1/2-d-r*d) := by
    apply pos_of_mul_pos_right (a := (m:ℝ)*d^2) _ (by positivity)
    simp only [div_eq_mul_inv] at hs' hdec ⊢
    nlinarith only [grow,hs',hdec]
  have hk := mul_le_mul_of_nonneg_left (scaled_k_lower hr hd.le hab n hn)
    (show 0 ≤ q*(n:ℝ) by positivity)
  have hsum : 0 < lower_mom r d n + q*n*scaled_k r d n := by
    have hh : lower_mom r d n - 3*q*n*n*(1/2+d)^(n-1)/(1/2-d-r*d) ≤
        lower_mom r d n + q*n*scaled_k r d n := by
      convert add_le_add_right hk (lower_mom r d n) using 1; ring
    exact hpos.trans_le hh
  have hmom := lower_mom_le (r := r) hd.le n (by omega)
  rw [coeff, kernel_scaled hab (by omega : 1 ≤ n)]
  nlinarith only [hmom,mul_pos (sq_pos_of_pos hd) hsum]

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07

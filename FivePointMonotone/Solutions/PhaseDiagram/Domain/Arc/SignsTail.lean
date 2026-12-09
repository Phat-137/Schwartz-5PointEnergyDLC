import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.SignsBase
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Infinite moment tails on the middle and upper charts

The two powers 2(1-a)^n + 4(1+ab)^n suffice as soon as their
first difference is nonnegative and their sum exceeds the endpoint.
For a negative exterior weight the entire rectangle above (0.08,0.32)
is covered by coordinate monotonicity starting with the seventh moment.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc
open FivePointMonotone.PhaseDiagram.Domain Set
noncomputable section

private lemma extend_power {a b x y : ℝ} {m n : ℕ}
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hxy : x ≤ y)
    (h : a*x^m ≤ b*y^m) (hn : m ≤ n) : a*x^n ≤ b*y^n := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hxy (mul_nonneg ha (pow_nonneg hx n))).trans
      (mul_le_mul_of_nonneg_right ih (hx.trans hxy))

theorem positive_moment_tail {a b : ℝ} {m n : ℕ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1/2) (hm : 1 ≤ m)
    (hs : 6 + 3*(1/2 : ℝ)^m < 2*(1-a)^m + 4*(1+a*b)^m)
    (hd : (1-a)^m ≤ 2*b*(1+a*b)^m) (hn : m ≤ n) :
    0 < shiftedMoment n (a,b) := by
  have hb' : 0 < b := ha.trans hab
  have hu : 0 ≤ 1-a := by linarith
  have hz : 1-a ≤ 1+a*b := by nlinarith
  have grow : 2*(1-a)^m + 4*(1+a*b)^m ≤ 2*(1-a)^n + 4*(1+a*b)^n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hg := extend_power zero_le_one hu hz (by simpa only [one_mul] using hd :
        1*(1-a)^m ≤ 2*b*(1+a*b)^m) hk
      apply ih.trans
      rw [pow_succ, pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left hg ha.le]
  have ht := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hn
  rw [shiftedMoment, endpoint_eq _ (hm.trans hn), moment_eq]
  have hv : 0 ≤ (1-b)^n := pow_nonneg (by linarith) _
  have hp : 0 ≤ (2*a^2)^n := by positivity
  have hq : 0 ≤ (2*b^2)^n := by positivity
  linarith only [hs, grow, ht, hv, hp, hq]

theorem positive_coeff_tail {a b β : ℝ} {m n : ℕ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1/2) (hβ : 0 < β) (hm : 1 ≤ m)
    (hs : 6 + 3*(1/2 : ℝ)^m < 2*(1-a)^m + 4*(1+a*b)^m)
    (hd : (1-a)^m ≤ 2*b*(1+a*b)^m)
    (hk : b*(1-b)^(m-1) ≤ a*(1-a)^(m-1)) (hn : m ≤ n) : 0 < coeff n (a,b) β := by
  have hu := extend_power (ha.trans hab).le (by linarith : 0 ≤ 1-b)
    (sub_le_sub_left hab.le 1) hk (Nat.sub_le_sub_right hn 1)
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 2*a^2)
    (by nlinarith : 2*a^2 ≤ 2*b^2) n
  have hkn : 0 ≤ momentKernel n (a,b) := by
    rw [kernel_eq hab, kn]
    exact div_nonneg (by linarith only [hu, hp]) (sub_pos.mpr hab).le
  exact add_pos_of_pos_of_nonneg (positive_moment_tail ha hab hb hm hs hd hn)
    (mul_nonneg (mul_nonneg hβ.le (Nat.cast_nonneg _)) hkn)

private lemma above_corner {x₀ x y : ℝ} {n : ℕ} (hn : 7 ≤ n)
    (h₀ : 0 ≤ x₀) (hx : x₀ ≤ x) (hx' : x ≤ 1/2) (hy : 0 < y)
    (hp : (1-x₀)^6 ≤ 2*y*(1+x₀*y)^6) :
    shiftedMoment n (x₀,y) ≤ shiftedMoment n (x,y) := by
  let f := fun t => shiftedMoment n (t,y)
  have hdiff (t : ℝ) (ht : t ∈ Icc x₀ x) : 0 ≤ deriv f t := by
    have ht₀ := h₀.trans ht.1
    have hz := mul_nonneg ht₀ hy.le
    have hstart : 1*(1-t)^6 ≤ 2*y*(1+t*y)^6 := by
      rw [one_mul]
      have h₁ := pow_le_pow_left₀ (by linarith only [ht.2,hx'] : 0 ≤ 1-t)
        (sub_le_sub_left ht.1 1) 6
      have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+x₀*y)
        (add_le_add_right (mul_le_mul_of_nonneg_right ht.1 hy.le) 1) 6
      exact h₁.trans (hp.trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
    have hg := extend_power zero_le_one (by linarith only [ht.2,hx'] : 0 ≤ 1-t)
      (by linarith only [hz,ht₀] : 1-t ≤ 1+t*y) hstart (show 6 ≤ n-1 by omega)
    rw [show deriv f t = _ from (moment_deriv t y n).deriv]
    exact mul_nonneg (Nat.cast_nonneg _) (by
      linarith only [hg, show 0 ≤ 4*t*(2*t^2)^(n-1) by positivity])
  have hm : MonotoneOn f (Icc x₀ x) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t _ => (moment_deriv t y n).continuousAt.continuousWithinAt)
    (fun t _ => (moment_deriv t y n).differentiableAt.differentiableWithinAt)
    (fun t ht => hdiff t (interior_subset ht))
  exact hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx

theorem exterior_moment {a b : ℝ} (ha : 8/100 ≤ a) (hb : 32/100 ≤ b)
    (ha' : a ≤ 1/2) (hb' : b ≤ 1/2) (n : ℕ) (hn : 7 ≤ n) :
    0 < shiftedMoment n (a,b) := by
  have hcorner : 0 < shiftedMoment n (8/100,32/100) := by
    by_cases ht : 10 ≤ n
    · exact positive_moment_tail (by norm_num) (by norm_num) (by norm_num) (by decide : 1 ≤ 10)
        (by norm_num) (by norm_num) ht
    have hn' : n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hn' with rfl | rfl | rfl <;>
      rw [shiftedMoment, endpoint_eq _ (by decide), moment_eq] <;> norm_num
  have h₁ := above_corner hn (by norm_num : (0:ℝ) ≤ 32/100) hb hb'
    (by norm_num : (0:ℝ) < 8/100) (by norm_num)
  have hsym (x y : ℝ) : shiftedMoment n (x,y) = shiftedMoment n (y,x) := by
    rw [shiftedMoment, shiftedMoment, moment_eq n x y, moment_eq n y x, mul_comm x y]
    ring
  rw [hsym, hsym b] at h₁
  have h₂ := above_corner hn (by norm_num : (0:ℝ) ≤ 8/100) ha ha'
    (by linarith : 0 < b) (by
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 + 8/100*(32/100))
        (show 1 + 8/100*(32/100) ≤ 1 + 8/100*b by linarith) 6
      exact le_trans (by norm_num : (1-8/100 : ℝ)^6 ≤ 2*(32/100)*(1 + 8/100*(32/100))^6)
        (mul_le_mul (by linarith) hp (by positivity) (by linarith)))
  exact (hcorner.trans_le h₁).trans_le h₂

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc

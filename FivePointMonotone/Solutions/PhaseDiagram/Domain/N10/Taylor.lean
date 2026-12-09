import FivePointMonotone.Solutions.PhaseDiagram.Domain.N10.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Scalar inequalities used for the normalized energy

For the first pair we bound the exponent derivative and the value together.
In the series for r sinh r - p (cosh r - 1), the multiplier of r^(2n)/(2n)!
is 2n-p. All coefficients from n = 1 on are nonnegative when p ≤ 2.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N10
open Set
noncomputable section

lemma even_est (r : ℝ) : 1+r^2/2+(r^2)^2/24+(r^2)^3/720 ≤ Real.cosh r := by
  have h := (Real.hasSum_cosh r).summable.sum_le_tsum (Finset.range 4)
    (fun n _ => div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (by positivity))
  rw [(Real.hasSum_cosh r).tsum_eq] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

lemma pair_est (r : ℝ) {p : ℝ} (hp : p ≤ 2) :
    (1-p/2)*r^2+(4-p)*(r^2)^2/24+(6-p)*(r^2)^3/720 ≤
      r*Real.sinh r - p*(Real.cosh r-1) := by
  have hc := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh r)
  simp only [Finset.sum_range_one, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at hc
  have hd := ((Real.hasSum_sinh r).mul_left r).sub (hc.mul_left p)
  have hn (n : ℕ) :
      0 ≤ r * (r^(2*n+1)/((2*n+1).factorial:ℝ)) -
        p * (r^(2*(n+1))/((2*(n+1)).factorial:ℝ)) := by
    rw [show 2*(n+1) = 2*n+1+1 by omega, Nat.factorial_succ (2*n+1), pow_succ _ (2*n+1)]
    push_cast
    field_simp
    have he : 0 ≤ r^(2*n+1)*r := by
      rw [← pow_succ, show 2*n+1+1 = 2*(n+1) by omega, pow_mul]
      positivity
    linarith only [mul_nonneg he (show 0 ≤ (2:ℝ)*n+1+1-p by
      linarith only [hp, Nat.cast_nonneg (α := ℝ) n])]
  have h := hd.summable.sum_le_tsum (Finset.range 3) (fun n _ => hn n)
  rw [hd.tsum_eq] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

lemma exp_est {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    lowExp t ≤ Real.exp t ∧ Real.exp t ≤ highExp t ∧
    Real.exp t - 1 - t ≤ t^2/2+t^3/6+t^4/19 := by
  have hl := Real.sum_le_exp_of_nonneg ht 5
  have hu := Real.exp_bound' ht ht' (n := 5) (by decide)
  have he := Real.exp_bound' ht ht' (n := 4) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hl hu he
  unfold highExp lowExp
  exact ⟨by linarith only [hl], by linarith only [hu],
    by linarith only [he, show 0 ≤ t^4 by positivity]⟩

private lemma rising {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x := by
  rcases hx.eq_or_lt with rfl | h
  · exact le_rfl
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have h₀ := hg t ht.1.le
  rw [he] at h₀
  rw [le_div_iff₀ (sub_pos.mpr h), zero_mul] at h₀
  exact sub_nonneg.mp h₀

lemma exp_minus_est {x : ℝ} (hx : 0 ≤ x) :
    1-x+x^2/2-x^3/6 ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ 1-x+x^2/2 := by
  have hu (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ≤ 1-t+t^2/2 := by
    have h := rising (f := fun r => 1-r+r^2/2 - Real.exp (-r))
      (g := fun r => -1+r+Real.exp (-r)) (fun r => by
        have d := hasDerivAt_id' r
        refine (((d.const_sub 1).fun_add ((d.fun_pow 2).div_const 2)).fun_sub
          d.fun_neg.exp).congr_deriv ?_
        norm_num) (fun r _ => by linarith only [Real.add_one_le_exp (-r)]) ht
    norm_num at h
    linarith
  refine ⟨?_, hu _ hx⟩
  have h := rising (f := fun r => Real.exp (-r) - (1-r+r^2/2-r^3/6))
    (g := fun r => 1-r+r^2/2 - Real.exp (-r)) (fun r => by
      have d := hasDerivAt_id' r
      refine (d.fun_neg.exp.fun_sub (((d.const_sub 1).fun_add ((d.fun_pow 2).div_const 2)).fun_sub
        ((d.fun_pow 3).div_const 6))).congr_deriv ?_
      norm_num
      ring) (fun r hr => sub_nonneg.mpr (hu r hr)) hx
  norm_num at h
  linarith

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N10

import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.AnalyticExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Monotonicity of every normalized exponential remainder -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open Set MeasureTheory
noncomputable section

theorem continuous_expRemainder (j : ℕ) : Continuous (expRemainder j) :=
  continuous_iff_continuousAt.mpr fun x => (analytic_expRemainder j x).continuousAt

private theorem continuous_integrand (j : ℕ) (x : ℝ) :
    Continuous (fun t : ℝ => t^j*expRemainder j (t*x)) :=
  (continuous_id.pow j).mul ((continuous_expRemainder j).comp
    (continuous_id.mul continuous_const))

private theorem der_primitive (j : ℕ) (x t : ℝ) :
    HasDerivAt (fun t : ℝ => t^(j+1)*expRemainder (j+1) (t*x))
      (t^j*expRemainder j (t*x)) t := by
  have hd := ((hasDerivAt_id t).pow (j+1)).mul
    ((der_expRemainder (j+1) (t*x)).comp t ((hasDerivAt_id t).mul_const x))
  convert hd using 1
  · funext y
    rfl
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, id_eq, one_mul, mul_one,
      Function.comp_apply, Pi.pow_apply, pow_succ]
    have h₀ := expRemainder_recurrence j (t*x)
    have h₁ := expRemainder_recurrence (j+1) (t*x)
    have hc : (1 / (j.factorial : ℝ)) = (j+1:ℝ) / ((j+1).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      have hf : (j.factorial:ℝ) ≠ 0 := by positivity
      have hj : (j:ℝ)+1 ≠ 0 := by positivity
      field_simp
    rw [hc] at h₀
    linear_combination t^j*h₀ - ((j:ℝ)+1)*t^j*h₁

theorem expRemainder_integral (j : ℕ) (x : ℝ) :
    expRemainder (j+1) x = ∫ t in (0:ℝ)..1, t^j*expRemainder j (t*x) := by
  have hi := (continuous_integrand j x).intervalIntegrable (μ := volume) 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => der_primitive j x t) hi
  simpa only [one_pow, one_mul, zero_pow (by omega : j+1 ≠ 0), zero_mul, sub_zero]
    using h.symm

theorem monotone_expRemainder (j : ℕ) : Monotone (expRemainder j) := by
  induction j with
  | zero => exact Real.exp_monotone
  | succ j hj =>
    intro x y hxy
    rw [expRemainder_integral,expRemainder_integral]
    exact intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      ((continuous_integrand j x).intervalIntegrable 0 1)
      ((continuous_integrand j y).intervalIntegrable 0 1)
      (fun t ht => mul_le_mul_of_nonneg_left
        (hj (mul_le_mul_of_nonneg_left hxy ht.1)) (pow_nonneg ht.1 _))

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07

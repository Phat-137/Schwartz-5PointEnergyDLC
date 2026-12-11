import FivePointMonotone.Solutions.PhaseDiagram.Domain.Bounds
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Analytic exponential remainders used at the endpoint -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open Set
noncomputable section

/-- `expRemainder j x = sum_n x^n/(n+j)!`, analytically continued at zero. -/
def expRemainder : ℕ → ℝ → ℝ
  | 0 => Real.exp
  | j + 1 => dslope (expRemainder j) 0

private def remainderSeries : ℕ → FormalMultilinearSeries ℝ ℝ ℝ
  | 0 => NormedSpace.expSeries ℝ ℝ
  | j + 1 => (remainderSeries j).fslope

private theorem remainderSeries_coeff (j n : ℕ) :
    (remainderSeries j).coeff n = 1 / ((n + j).factorial : ℝ) := by
  induction j generalizing n with
  | zero =>
    simp only [remainderSeries, FormalMultilinearSeries.coeff]
    simpa using NormedSpace.expSeries_apply_eq_div (𝕂 := ℝ) (1 : ℝ) n
  | succ j hj =>
    simp only [remainderSeries, FormalMultilinearSeries.coeff_fslope, hj]
    rw [show n + 1 + j = n + (j + 1) by omega]

private theorem expRemainder_series (j : ℕ) :
    HasFPowerSeriesAt (expRemainder j) (remainderSeries j) 0 := by
  induction j with
  | zero =>
    simpa only [expRemainder, remainderSeries, Real.exp_eq_exp_ℝ] using
      (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := ℝ))
  | succ j hj => exact hj.dslope_fslope

theorem expRemainder_zero (j : ℕ) : expRemainder j 0 = 1 / (j.factorial : ℝ) := by
  have hh := (expRemainder_series j).coeff_zero 1
  change (remainderSeries j).coeff 0 = expRemainder j 0 at hh
  simpa only [remainderSeries_coeff, zero_add] using hh.symm

theorem analytic_expRemainder (j : ℕ) (x : ℝ) : AnalyticAt ℝ (expRemainder j) x := by
  induction j with
  | zero =>
    simpa only [expRemainder, Real.exp_eq_exp_ℝ] using
      (NormedSpace.exp_analytic (𝕂 := ℝ) (𝔸 := ℝ) x)
  | succ j hj => exact hj.dslope 0

theorem expRemainder_step (j : ℕ) (x : ℝ) (hx : x ≠ 0) :
    expRemainder (j + 1) x = (expRemainder j x - 1 / (j.factorial : ℝ)) / x := by
  rw [expRemainder, dslope_of_ne _ hx, slope_fun_def_field, expRemainder_zero]
  simp only [sub_zero]

theorem expRemainder_recurrence (j : ℕ) (x : ℝ) :
    expRemainder j x = 1 / (j.factorial : ℝ) + x * expRemainder (j + 1) x := by
  have hh := sub_smul_dslope (expRemainder j) 0 x
  rw [sub_zero, smul_eq_mul, expRemainder_zero] at hh
  change x * expRemainder (j + 1) x = expRemainder j x - 1 / (j.factorial : ℝ) at hh
  linarith

theorem expRemainder_taylor (j N : ℕ) (x : ℝ) :
    expRemainder j x = (∑ i ∈ Finset.range N, x ^ i / ((i + j).factorial : ℝ)) +
      x ^ N * expRemainder (N + j) x := by
  induction N with
  | zero => simp
  | succ N hN =>
    rw [Finset.sum_range_succ, hN, expRemainder_recurrence (N + j) x]
    have he : N + j + 1 = N + 1 + j := by omega
    rw [he, pow_succ]
    ring

/-- A uniform bound for normalized remainders; no division by a small
argument is used when evaluating this estimate. -/
theorem expRemainder_abs_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| ≤ 1) :
    |expRemainder k x| ≤ 2 / (k.factorial : ℝ) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hconst : (k + 1 : ℝ) / ((k.factorial : ℝ) * k) ≤ 2 / (k.factorial : ℝ) := by
    apply (div_le_div_iff₀ (mul_pos hfac hk0) hfac).mpr
    have hr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  by_cases hx0 : x = 0
  · subst x
    rw [expRemainder_zero, abs_of_nonneg (one_div_nonneg.mpr hfac.le)]
    exact div_le_div_of_nonneg_right (by norm_num) hfac.le
  · have hTaylor := expRemainder_taylor 0 k x
    simp only [expRemainder, Nat.add_zero] at hTaylor
    have hErr : Real.exp x - (∑ i ∈ Finset.range k, x ^ i / (i.factorial : ℝ)) =
        x ^ k * expRemainder k x := by linarith only [hTaylor]
    have hbound := Real.exp_bound hx (by omega : 0 < k)
    rw [hErr, abs_mul, abs_pow] at hbound
    simp only [Nat.cast_succ] at hbound
    have hp : 0 < |x| ^ k := pow_pos (abs_pos.mpr hx0) _
    have hh : |expRemainder k x| ≤ (k + 1 : ℝ) / ((k.factorial : ℝ) * k) := by
      exact (mul_le_mul_iff_right₀ hp).mp hbound
    exact hh.trans hconst

/-- Kernel-friendly Taylor remainder for all normalized exponential functions. -/
theorem expRemainder_taylor_bound (j N : ℕ) (hN : 1 ≤ N) {x : ℝ} (hx : |x| ≤ 1) :
    |expRemainder j x - ∑ i ∈ Finset.range N, x ^ i / ((i + j).factorial : ℝ)| ≤
      2 * |x| ^ N / ((N + j).factorial : ℝ) := by
  rw [expRemainder_taylor j N x, add_sub_cancel_left, abs_mul, abs_pow]
  have hb := expRemainder_abs_le (k := N + j) (by omega) hx
  have hp : 0 ≤ |x| ^ N := pow_nonneg (abs_nonneg _) _
  calc
    _ ≤ |x| ^ N * (2 / ((N + j).factorial : ℝ)) := mul_le_mul_of_nonneg_left hb hp
    _ = _ := by ring


theorem der_expRemainder (j : ℕ) (x : ℝ) :
    HasDerivAt (expRemainder j)
      (expRemainder j x - j * expRemainder (j+1) x) x := by
  induction j with
  | zero => simpa [expRemainder] using Real.hasDerivAt_exp x
  | succ j ih =>
    have hd := (analytic_expRemainder (j+1) x).differentiableAt.hasDerivAt
    by_cases hx : x = 0
    · subst x
      have hz : deriv (expRemainder (j+1)) 0 = 1 / ((j+2).factorial : ℝ) := by
        rw [← dslope_same, ← expRemainder, expRemainder_zero]
      convert hd using 1
      rw [hz, expRemainder_zero, expRemainder_zero]
      simp only [show j+2 = (j+1)+1 by omega, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hf : (j.factorial : ℝ) ≠ 0 := by positivity
      have hj : (j:ℝ)+1+1 ≠ 0 := by positivity
      field_simp
      ring
    · have hr : HasDerivAt (expRemainder j)
          (expRemainder (j+1) x + x * deriv (expRemainder (j+1)) x) x := by
        convert ((hasDerivAt_const x (1 / (j.factorial : ℝ))).add
          ((hasDerivAt_id x).mul hd)) using 1
        · funext y
          exact expRemainder_recurrence j y
        · simp only [id_eq, one_mul]; ring
      have he := hr.unique ih
      have ht := expRemainder_recurrence (j+1) x
      have hs := expRemainder_recurrence j x
      have hc : (1 / (j.factorial : ℝ)) = (j+1 : ℝ) / ((j+1).factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        have hf : (j.factorial : ℝ) ≠ 0 := by positivity
        have hj : (j:ℝ)+1 ≠ 0 := by positivity
        field_simp
      apply hd.congr_deriv
      apply (mul_left_cancel₀ hx)
      rw [hc] at hs
      push_cast
      linear_combination he + hs - ((j:ℝ)+1)*ht

theorem expRemainder_abs_le_four {k : ℕ} (hk : 8 ≤ k) {x : ℝ} (hx : |x| ≤ 4) :
    |expRemainder k x| ≤ 2 / (k.factorial : ℝ) := by
  have hf : (0:ℝ) < k.factorial := by positivity
  by_cases hx0 : x = 0
  · subst x
    rw [expRemainder_zero, abs_of_nonneg (one_div_nonneg.mpr hf.le)]
    exact div_le_div_of_nonneg_right (by norm_num) hf.le
  · have hc : ‖(x:ℂ)‖ / (k+1:ℕ) ≤ 1/2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by positivity)]
      have hkr : (8:ℝ) ≤ k := by exact_mod_cast hk
      push_cast
      linarith only [hx,hkr]
    have he : |Real.exp x - ∑ i ∈ Finset.range k, x^i / i.factorial| ≤
        |x|^k / k.factorial * 2 := by
      convert Complex.exp_bound' hc using 1 <;> norm_cast
    have ht := expRemainder_taylor 0 k x
    simp only [expRemainder, Nat.add_zero] at ht
    have hdiff : Real.exp x - ∑ i ∈ Finset.range k, x^i / i.factorial =
        x^k * expRemainder k x := by linarith only [ht]
    rw [hdiff, abs_mul, abs_pow] at he
    have hp : 0 < |x|^k := pow_pos (abs_pos.mpr hx0) _
    apply (mul_le_mul_iff_right₀ hp).mp
    convert he using 1 <;> ring

theorem expRemainder_taylor_bound_four (j : ℕ) {x : ℝ} (hx : |x| ≤ 4) :
    |expRemainder j x - ∑ i ∈ Finset.range 32, x^i / ((i+j).factorial : ℝ)| ≤
      2 * 4^32 / ((32+j).factorial : ℝ) := by
  rw [expRemainder_taylor j 32 x, add_sub_cancel_left, abs_mul, abs_pow]
  have hb := expRemainder_abs_le_four (k := 32+j) (by omega) hx
  have hp := pow_le_pow_left₀ (abs_nonneg x) hx 32
  calc
    _ ≤ |x|^32 * (2 / ((32+j).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ 4^32 * (2 / ((32+j).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07

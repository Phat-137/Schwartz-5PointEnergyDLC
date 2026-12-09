import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Calculus.DSlope

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain

noncomputable section

/-- Factoring the exponential difference through its slope at zero gives a jointly
continuous extension, including zero exponents and equal arguments. -/
private def gaussianSlope (l x y : ℝ) : ℝ :=
  l * gaussian l y * dslope Real.exp 0 (l * (x - y))

private lemma gaussianSlope_self (l x : ℝ) :
    gaussianSlope l x x = l * gaussian l x := by
  simp [gaussianSlope, Real.deriv_exp]

private lemma gaussianSlope_mul (l x y : ℝ) :
    (x - y) * gaussianSlope l x y = gaussian l x - gaussian l y := by
  have hs := sub_smul_dslope Real.exp 0 (l * (x - y))
  rw [sub_zero, smul_eq_mul, Real.exp_zero] at hs
  calc
    _ = gaussian l y * (l * (x - y) * dslope Real.exp 0 (l * (x - y))) := by
      unfold gaussianSlope
      ring
    _ = _ := by
      rw [hs, mul_sub, mul_one]
      unfold gaussian
      rw [← Real.exp_add, show l * y + l * (x - y) = l * x by ring]

/-- The product rule for divided differences, with no division on the right. -/
private lemma kernel_eq (l : ℝ) (p : Param) :
    kernel l p = p.1 * gaussianSlope l (-p.1) (-p.2) - gaussian l (-p.2) +
      2 * (p.1 + p.2) * (gaussian l (2 * p.1^2 - 1) +
        2 * p.2^2 * gaussianSlope l (2 * p.1^2 - 1) (2 * p.2^2 - 1)) := by
  rcases p with ⟨a, b⟩
  simp only [kernel]
  split
  · subst b
    rw [gaussianSlope_self, gaussianSlope_self, k]
    ring
  · rename_i hab
    apply (div_eq_iff (sub_ne_zero.mpr (Ne.symm hab))).mpr
    unfold h
    linear_combination -a * gaussianSlope_mul l (-a) (-b) +
      2 * b^2 * gaussianSlope_mul l (2 * a^2 - 1) (2 * b^2 - 1)

private lemma continuous_kernel : Continuous (fun p : ℝ × Param => kernel p.1 p.2) := by
  have hc : Continuous (dslope Real.exp 0) := by
    rw [← continuousOn_univ, continuousOn_dslope Filter.univ_mem]
    exact ⟨Real.continuous_exp.continuousOn, Real.differentiable_exp 0⟩
  simp_rw [kernel_eq, gaussianSlope, gaussian]
  fun_prop

private lemma hasDerivAt_h (l x : ℝ) : HasDerivAt (h l) (-(k l x)) x := by
  have hx := hasDerivAt_id' x
  have hsq := (hx.mul hx).const_mul (2 : ℝ)
  have hd := (hx.mul (hx.neg.const_mul l).exp).sub
    (hsq.mul ((hsq.sub_const 1).const_mul l).exp)
  unfold h
  simp only [pow_two]
  refine hd.congr_deriv ?_
  simp only [k, gaussian, pow_two, Pi.mul_apply, Pi.neg_apply]
  ring

/-- Exponential generating series with the common factor exp(l) on the value side. -/
private def ShiftedSeries (l : ℝ) (a : ℕ → ℝ) (x : ℝ) : Prop :=
  HasSum (fun n => a n * l^n / n.factorial) (Real.exp l * x)

variable {l x y : ℝ} {a b : ℕ → ℝ}

private lemma ShiftedSeries.add (ha : ShiftedSeries l a x) (hb : ShiftedSeries l b y) :
    ShiftedSeries l (fun n => a n + b n) (x + y) := by
  unfold ShiftedSeries at *
  rw [mul_add]
  exact (ha.add hb).congr_fun fun n => by ring

private lemma ShiftedSeries.sub (ha : ShiftedSeries l a x) (hb : ShiftedSeries l b y) :
    ShiftedSeries l (fun n => a n - b n) (x - y) := by
  unfold ShiftedSeries at *
  rw [mul_sub]
  exact (ha.sub hb).congr_fun fun n => by ring

private lemma ShiftedSeries.scale (ha : ShiftedSeries l a x) (c : ℝ) :
    ShiftedSeries l (fun n => c * a n) (c * x) := by
  unfold ShiftedSeries at *
  rw [mul_left_comm]
  exact (ha.mul_left c).congr_fun fun n => by ring

/-- Multiplication by l inserts a zero constant term and shifts the factorial. -/
private lemma ShiftedSeries.shift (ha : ShiftedSeries l a x) :
    ShiftedSeries l (fun n => n * a (n - 1)) (l * x) := by
  unfold ShiftedSeries at *
  rw [← hasSum_nat_add_iff' 1, mul_left_comm (Real.exp l)]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_div, sub_zero]
  refine (ha.mul_left l).congr_fun ?_
  intro n
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_assoc (↑(n + 1) : ℝ),
    mul_div_mul_left _ _ (by positivity), pow_succ]
  ring

private lemma gaussian_series (l t : ℝ) :
    ShiftedSeries l (fun n => (1 + t)^n) (gaussian l t) := by
  unfold ShiftedSeries gaussian
  rw [← Real.exp_add, show l + l * t = (1 + t) * l by ring, Real.exp_eq_exp_ℝ]
  simpa only [mul_pow] using NormedSpace.expSeries_div_hasSum_exp ((1 + t) * l)

private lemma moment_series (l : ℝ) (p : Param) :
    ShiftedSeries l (fun n => momentAt n p) (energyAt l p) := by
  have hapex := ((gaussian_series l (-p.1)).scale 2).add ((gaussian_series l (-p.2)).scale 2)
  have hcross := hapex.add ((gaussian_series l (p.1 * p.2)).scale 4)
  exact (hcross.add (gaussian_series l (2 * p.1^2 - 1))).add (gaussian_series l (2 * p.2^2 - 1))

private lemma powerSum_eq (n : ℕ) (u v : ℝ) :
    powerSum n u v = ∑ j ∈ Finset.range n, u^j * v^(n - 1 - j) := by
  rw [geom_sum₂_comm]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma powerSum_succ (n : ℕ) (u v : ℝ) :
    powerSum (n + 1) u v = u^n + v * powerSum n u v := by
  rw [powerSum_eq, powerSum_eq, Nat.add_sub_cancel, geom_sum₂_succ_eq]

/-- On the diagonal the geometric sum is n times a power, so the same series
follows by shifting the exponential series once. -/
private lemma gaussianSlope_series (l x y : ℝ) :
    ShiftedSeries l (fun n => powerSum n (1 + x) (1 + y)) (gaussianSlope l x y) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp_rw [powerSum_eq, geom_sum₂_self, gaussianSlope_self]
    exact (gaussian_series l x).shift
  · have hne := sub_ne_zero.mpr hxy
    have hs := ((gaussian_series l x).sub (gaussian_series l y)).scale (x - y)⁻¹
    rw [← gaussianSlope_mul, inv_mul_cancel_left₀ hne] at hs
    convert hs using 1
    funext n
    rw [powerSum_eq, ← geom_sum₂_mul, add_sub_add_left_eq_sub, mul_comm _ (x - y),
      inv_mul_cancel_left₀ hne]

private lemma kernel_series (l : ℝ) (p : Param) :
    ShiftedSeries l (fun n => momentKernel (n + 1) p) (kernel l p) := by
  rw [kernel_eq]
  simp only [momentKernel, Nat.add_sub_cancel, powerSum_succ]
  have hlin := ((gaussianSlope_series l (-p.1) (-p.2)).scale p.1).sub
    (gaussian_series l (-p.2))
  have hsq := (gaussian_series l (2 * p.1^2 - 1)).add
    ((gaussianSlope_series l (2 * p.1^2 - 1) (2 * p.2^2 - 1)).scale (2 * p.2^2))
  simpa only [← sub_eq_add_neg, add_sub_cancel] using hlin.add (hsq.scale (2 * (p.1 + p.2)))

private lemma radial_series (s l : ℝ) :
    ShiftedSeries l (fun n => radialMoment (n + 1) s) (radial s l) := by
  have hs := (gaussian_series l (-s)).sub
    (((gaussian_series l (s^2)).add (gaussian_series l (2 * s^2 - 1))).scale (2 * s))
  simp only [← sub_eq_add_neg, add_sub_cancel] at hs
  simp only [radialMoment, Nat.add_sub_cancel, radial]
  exact hs

private lemma polynomialExpansion : PolynomialExpansion := by
  constructor
  · intro p beta l _
    have hgap := (moment_series l p).sub (moment_series l endpoint)
    have hs := hgap.add ((kernel_series l p).shift.scale beta)
    rw [← mul_assoc beta] at hs
    refine HasSum.congr_fun hs ?_
    intro n
    cases n with
    | zero => simp [momentAt, familyEnergy, Foundation.depthEnergy]
    | succ n => simp [coeff, shiftedMoment, mul_assoc]
  · intro s l
    rw [mul_assoc]
    refine HasSum.congr_fun (radial_series s l).shift ?_
    rintro (_ | n) <;> simp

theorem a06 : a06Spec :=
  ⟨polynomialExpansion, continuous_kernel, hasDerivAt_h⟩

end

end FivePointMonotone.Solutions.PhaseDiagram.Domain

import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import FivePointMonotone.Solutions.Riesz.RZ6
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Order.Hom.Set
import Mathlib.Order.Monotone.Union
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Order.CompleteLattice.Finset

/-!
# PD-N04: the diagonal-end boundary chart

The regularized hyperbolic functions below have exact analytic extensions
at the diagonal. All numerical chart checks use bounded
kernel replays; no unmerged N03 implementation is imported.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain
open Set Filter
open scoped BigOperators Topology

noncomputable section
namespace N04

private theorem powerSum_ge_lower (m : ℕ) (u v : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u) :
    (m : ℝ) * v ^ (m - 1) ≤ powerSum m u v := by
  unfold powerSum
  calc
    _ = ∑ _j ∈ Finset.range m, v ^ (m - 1) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      calc
        v ^ (m - 1) = v ^ (m - 1 - j) * v ^ j := by
          rw [← pow_add, show m - 1 - j + j = m - 1 by omega]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hvu _) (pow_nonneg hv _)

private theorem powerSum_nonnegative (m : ℕ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ powerSum m u v := by
  unfold powerSum
  exact Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hu _) (pow_nonneg hv _)

/-- A positive depth-product contribution dominates all high-order endpoint moments.
The kernel contributes nonnegatively once the shallower depth times the order is at least one. -/
theorem support_tail {a b beta : ℝ} {n N : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1 / 2) (hbeta : 0 ≤ beta)
    (hN : 2 ≤ N) (hn : N ≤ n) (haN : 1 ≤ (N : ℝ) * a)
    (hmom : 6+3*(1/2 : ℝ)^N < 4*(1+a*b)^N) :
    0 < coeff n (a,b) beta := by
  have hbn : 0 ≤ b := ha.le.trans hab
  have hv : 0 ≤ 1-b := by linarith
  have hu : 0 ≤ 1-a := hv.trans (by linarith)
  have hn2 : 2 ≤ n := hN.trans hn
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  have haN' := haN.trans (mul_le_mul_of_nonneg_right hcast ha.le)
  have hnm : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hf : 1-b ≤ a * ((n-1 : ℕ) : ℝ) := by rw [hnm]; nlinarith only [haN', hab]
  have hpow := powerSum_ge_lower (n-1) (1-a) (1-b) hv (by linarith)
  have hfirst : (1-b)^(n-1) ≤ a * powerSum (n-1) (1-a) (1-b) := by
    calc
      _ = (1-b) * (1-b)^(n-1-1) := by
        rw [← pow_succ', show n - 1 - 1 + 1 = n - 1 by omega]
      _ ≤ (a * ((n - 1 : ℕ) : ℝ)) * (1-b)^(n-1-1) :=
        mul_le_mul_of_nonneg_right hf (pow_nonneg hv _)
      _ = a * (((n-1 : ℕ) : ℝ) * (1-b)^(n-1-1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow ha.le
  have hkernel : 0 ≤ momentKernel n (a,b) := by
    unfold momentKernel
    dsimp only
    exact add_nonneg (sub_nonneg.mpr hfirst)
      (mul_nonneg (by positivity) (powerSum_nonnegative _ _ _ (by positivity) (by positivity)))
  have hzero : (0 : ℝ)^n = 0 := zero_pow (by omega)
  have he : momentAt n endpoint = 6+3*(1/2 : ℝ)^n := by
    unfold momentAt endpoint familyEnergy FivePointMonotone.Foundation.depthEnergy
    norm_num [hzero]
    ring
  have hs : 4*(1+a*b)^n - (6+3*(1/2 : ℝ)^n) ≤ shiftedMoment n (a,b) := by
    unfold shiftedMoment
    rw [he]
    apply sub_le_sub_right
    unfold momentAt familyEnergy FivePointMonotone.Foundation.depthEnergy
    dsimp only
    have haa : 0 ≤ 1 + (2*a^2-1) := by nlinarith [sq_nonneg a]
    have hbb : 0 ≤ 1 + (2*b^2-1) := by nlinarith [sq_nonneg b]
    linarith [pow_nonneg (show 0 ≤ 1 + -a by linarith) n, pow_nonneg (show 0 ≤ 1 + -b by linarith) n, pow_nonneg haa n, pow_nonneg hbb n]
  have hp0 : (1 : ℝ) ≤ 1+a*b := by nlinarith only [mul_nonneg ha.le hbn]
  have hp := pow_le_pow_right₀ hp0 hn
  have hhalf : (1/2 : ℝ)^n ≤ (1/2 : ℝ)^N := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hh : 0 < shiftedMoment n (a,b) := by linarith only [hp, hhalf, hmom, hs]
  exact add_pos_of_pos_of_nonneg hh (mul_nonneg (mul_nonneg hbeta (Nat.cast_nonneg n)) hkernel)


/-! ## Analytic normalized exponential remainders -/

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


/-! ## Even remainders: diagonal-safe cosh and sinhc coordinates -/

def evenRemainder (j : ℕ) (x : ℝ) : ℝ :=
  (expRemainder j x + expRemainder j (-x)) / 2

theorem evenRemainder_neg (j : ℕ) (x : ℝ) : evenRemainder j (-x) = evenRemainder j x := by
  unfold evenRemainder
  rw [neg_neg]
  ring

theorem evenRemainder_zero (j : ℕ) : evenRemainder j 0 = 1 / (j.factorial : ℝ) := by
  simp [evenRemainder, expRemainder_zero]

theorem analytic_evenRemainder (j : ℕ) (x : ℝ) : AnalyticAt ℝ (evenRemainder j) x := by
  have h1 := analytic_expRemainder j x
  have h2 : AnalyticAt ℝ (fun t => expRemainder j (-t)) x :=
    (analytic_expRemainder j (-x)).comp (analyticAt_id.neg)
  exact (h1.add h2).div_const

theorem evenRemainder_recurrence (j : ℕ) (x : ℝ) :
    evenRemainder j x = 1 / (j.factorial : ℝ) + x ^ 2 * evenRemainder (j + 2) x := by
  have h0 := expRemainder_recurrence j x
  have h1 := expRemainder_recurrence j (-x)
  have h2 := expRemainder_recurrence (j + 1) x
  have h3 := expRemainder_recurrence (j + 1) (-x)
  unfold evenRemainder
  rw [h0, h1, h2, h3]
  ring

theorem evenRemainder_cosh (x : ℝ) : evenRemainder 0 x = Real.cosh x := by
  simp [evenRemainder, expRemainder, Real.cosh_eq]

theorem mul_evenRemainder_sinh (x : ℝ) : x * evenRemainder 1 x = Real.sinh x := by
  have h0 := expRemainder_recurrence 0 x
  have h1 := expRemainder_recurrence 0 (-x)
  simp only [expRemainder, Nat.factorial_zero, Nat.cast_one, div_one] at h0 h1
  rw [Real.sinh_eq, h0, h1]
  unfold evenRemainder
  simp only [expRemainder]
  ring

theorem evenRemainder_sinh_div (x : ℝ) (hx : x ≠ 0) :
    evenRemainder 1 x = Real.sinh x / x := by
  apply (eq_div_iff hx).mpr
  simpa only [mul_comm] using mul_evenRemainder_sinh x

theorem cosh_sub_evenRemainder (x : ℝ) :
    Real.cosh x - evenRemainder 1 x = x ^ 2 * (evenRemainder 2 x - evenRemainder 3 x) := by
  have h0 := evenRemainder_recurrence 0 x
  have h1 := evenRemainder_recurrence 1 x
  norm_num only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h0 h1
  rw [evenRemainder_cosh] at h0
  linarith

theorem hasDerivAt_evenRemainder_zero (x : ℝ) :
    HasDerivAt (evenRemainder 0) (x * evenRemainder 1 x) x := by
  have he : evenRemainder 0 = Real.cosh := funext evenRemainder_cosh
  rw [he, mul_evenRemainder_sinh]
  exact Real.hasDerivAt_cosh x

theorem hasDerivAt_evenRemainder_one (x : ℝ) :
    HasDerivAt (evenRemainder 1) (x * (evenRemainder 2 x - evenRemainder 3 x)) x := by
  by_cases hx : x = 0
  · subst x
    have hd : HasDerivAt (evenRemainder 1) (deriv (evenRemainder 1) 0) (0 : ℝ) :=
      (analytic_evenRemainder 1 0).differentiableAt.hasDerivAt
    have hd' : HasDerivAt (evenRemainder 1) (deriv (evenRemainder 1) 0) ((fun t : ℝ => -t) 0) := by
      simpa only [neg_zero] using hd
    have hn : HasDerivAt (fun t : ℝ => evenRemainder 1 (-t))
        (deriv (evenRemainder 1) 0 * (-1)) 0 := hd'.comp 0 ((hasDerivAt_id' (0 : ℝ)).neg)
    have he : (fun t => evenRemainder 1 (-t)) = evenRemainder 1 := funext (evenRemainder_neg 1)
    rw [he] at hn
    have hz : deriv (evenRemainder 1) 0 = 0 := by
      have hh := hn.unique hd
      norm_num at hh
      linarith
    simpa only [hz, zero_mul] using hd
  · have hq := (Real.hasDerivAt_sinh x).div (hasDerivAt_id' x) hx
    simp only [mul_one] at hq
    have hd : HasDerivAt (evenRemainder 1) ((Real.cosh x * x - Real.sinh x) / x ^ 2) x := by
      apply hq.congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact evenRemainder_sinh_div y hy
    have he : (Real.cosh x * x - Real.sinh x) / x ^ 2 =
        x * (evenRemainder 2 x - evenRemainder 3 x) := by
      rw [← mul_evenRemainder_sinh x]
      have hcs := cosh_sub_evenRemainder x
      apply (div_eq_iff (pow_ne_zero 2 hx)).mpr
      nlinarith only [congrArg (fun y : ℝ => x * y) hcs]
    rw [he] at hd
    exact hd

private theorem even_partial_sum (j N : ℕ) (x : ℝ) :
    ((∑ i ∈ Finset.range (2 * N), x ^ i / ((i + j).factorial : ℝ)) +
      (∑ i ∈ Finset.range (2 * N), (-x) ^ i / ((i + j).factorial : ℝ))) / 2 =
        ∑ i ∈ Finset.range N, (x ^ 2) ^ i / ((2 * i + j).factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N hN =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have heven : (-x) ^ (2 * N) = x ^ (2 * N) := by simp [pow_mul]
    have hodd : (-x) ^ (2 * N + 1) = -x ^ (2 * N + 1) := by simp [pow_add, pow_mul]
    rw [heven, hodd]
    rw [← pow_mul] at *
    simp only [neg_div]
    linarith only [hN]

theorem evenRemainder_taylor_bound (j N : ℕ) (hN : 1 ≤ N) {x : ℝ} (hx : |x| ≤ 1) :
    |evenRemainder j x - ∑ i ∈ Finset.range N, (x ^ 2) ^ i / ((2 * i + j).factorial : ℝ)| ≤
      2 * |x| ^ (2 * N) / ((2 * N + j).factorial : ℝ) := by
  have hP := expRemainder_taylor_bound j (2 * N) (by omega) hx
  have hM := expRemainder_taylor_bound j (2 * N) (by omega)
    (show |(-x)| ≤ 1 by simpa only [abs_neg] using hx)
  simp only [abs_neg] at hM
  have hsum := even_partial_sum j N x
  have he : evenRemainder j x -
      (∑ i ∈ Finset.range N, (x ^ 2) ^ i / ((2 * i + j).factorial : ℝ)) =
      ((expRemainder j x - ∑ i ∈ Finset.range (2 * N), x ^ i / ((i + j).factorial : ℝ)) +
        (expRemainder j (-x) - ∑ i ∈ Finset.range (2 * N), (-x) ^ i / ((i + j).factorial : ℝ))) / 2 := by
    unfold evenRemainder
    linarith only [hsum]
  rw [he, abs_div]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have habs := abs_add_le
    (expRemainder j x - ∑ i ∈ Finset.range (2 * N), x ^ i / ((i + j).factorial : ℝ))
    (expRemainder j (-x) - ∑ i ∈ Finset.range (2 * N), (-x) ^ i / ((i + j).factorial : ℝ))
  linarith only [hP, hM, habs]

open FivePointMonotone.Solutions.Riesz.Certify

def expSmall (a : J) : J :=
  (J.sum (fun i => a.pow i / J.lit i.factorial) 29).grow 1 (a.ok && decide (a.upper ≤ S))
theorem expSmall_sound {a : J} {x : ℝ} (ha : Encl 0 a x) : Encl 0 (expSmall a) (Real.exp x) := by
  have ht : |(0 : ℝ)| ≤ 1 := by norm_num
  unfold expSmall
  have h := Encl.sum (t := 0) (f := fun i => a.pow i / J.lit i.factorial)
    (g := fun i => x^i / i.factorial) 29 fun i _ => (ha.pow ht i).div (Encl.num 0 _) ht
  apply h.grow
  intro _ hh
  obtain ⟨ho,hu⟩ := Bool.and_eq_true_iff.mp hh
  have hb : (a.upper : ℝ) ≤ S := by exact_mod_cast of_decide_eq_true hu
  have hx : |x| ≤ 1 := by
    have hv := (ha.abs_le ht ho).trans hb
    rw [abs_mul, abs_of_pos spos] at hv
    exact le_of_mul_le_mul_left (by simpa using hv) spos
  rw [abs_mul, abs_of_pos spos]
  apply (mul_le_mul_of_nonneg_left (Real.exp_bound hx (by decide : 0 < 29)) spos.le).trans
  have hp : |x|^29 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  norm_num [S, Nat.factorial]
  linarith only [hp]
def expFull (a : J) : J := (expSmall (a / J.lit 32)).pow 32
theorem expFull_sound {a : J} {x : ℝ} (ha : Encl 0 a x) : Encl 0 (expFull a) (Real.exp x) := by
  have ht : |(0 : ℝ)| ≤ 1 := by norm_num
  have h := (expSmall_sound (ha.div (Encl.lit 0 32) ht)).pow ht 32
  have he : Real.exp (x / (32 : ℝ)) ^ 32 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simpa only [expFull, Int.cast_ofNat, he] using h
private def literal (q : ℚ) : J :=
  if q.den = 1 then J.lit q.num else ⟨[q.num * S / q.den], 1, true⟩

private theorem literal_sound (q : ℚ) : Encl 0 (literal q) (q : ℝ) := by
  unfold literal
  split_ifs with h
  · have hq : (q : ℝ) = (q.num : ℝ) := by rw [Rat.cast_def, h]; simp
    rw [hq]
    exact Encl.lit 0 q.num
  · intro _
    have hd : (0 : ℤ) < q.den := by exact_mod_cast q.pos
    have hdr : (0 : ℝ) < q.den := by exact_mod_cast q.pos
    let v : ℤ := q.num * S / q.den
    have hlo : (q.den : ℝ) * (v : ℝ) ≤ ((q.num * S : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_self_le (x := q.num * S) hd.ne')
    have hhi := roundUp (x := q.num * S) hd
    change ((q.num * S : ℤ) : ℝ) ≤ ((v : ℝ) + 1) * q.den at hhi
    have he : (S : ℝ) * (q : ℝ) = ((q.num * S : ℤ) : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def]
      push_cast
      ring
    simp only [value, zero_mul, add_zero, Int.cast_one]
    change |(S : ℝ) * (q : ℝ) - (v : ℝ)| ≤ 1
    rw [he, abs_le]
    have hl : (v : ℝ) ≤ ((q.num * S : ℤ) : ℝ) / (q.den : ℝ) :=
      (le_div_iff₀ hdr).mpr (by nlinarith only [hlo])
    have hu := (div_le_iff₀ hdr).mpr hhi
    constructor <;> linarith

private def box (lo hi : ℚ) : J :=
  (literal ((lo + hi) / 2)).grow (Int.ceil ((S : ℚ) * ((hi - lo) / 2))) true

private theorem box_sound (lo hi : ℚ) (x : ℝ) (hx : x ∈ Icc (lo : ℝ) (hi : ℝ)) :
    Encl 0 (box lo hi) x := by
  apply (literal_sound ((lo + hi) / 2)).grow
  intro _ _
  have hmid : |x - (((lo + hi) / 2 : ℚ) : ℝ)| ≤ (((hi - lo) / 2 : ℚ) : ℝ) := by
    push_cast
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hceil : (S : ℝ) * ((((hi - lo) / 2 : ℚ)) : ℝ) ≤
      (Int.ceil ((S : ℚ) * ((hi - lo) / 2)) : ℝ) := by
    exact_mod_cast (Int.le_ceil ((S : ℚ) * ((hi - lo) / 2)))
  rw [abs_mul, abs_of_pos spos]
  exact (mul_le_mul_of_nonneg_left hmid spos.le).trans hceil


/-- Even exponential Taylor model. The argument encloses the square. -/
def evenModel (j : ℕ) (a : J) : J :=
  (J.sum (fun i => a.pow i / J.lit (2*i+j).factorial) 13).grow 1
    (a.ok && decide (a.upper ≤ S))

theorem evenModel_sound (j : ℕ) {a : J} {x : ℝ} (ha : Encl 0 a (x^2)) :
    Encl 0 (evenModel j a) (evenRemainder j x) := by
  have ht : |(0 : ℝ)| ≤ 1 := by norm_num
  unfold evenModel
  have h := Encl.sum (t := 0)
    (f := fun i => a.pow i / J.lit (2*i+j).factorial)
    (g := fun i => (x^2)^i / ((2*i+j).factorial : ℝ)) 13
    (fun i _ => (ha.pow ht i).div (Encl.num 0 _) ht)
  apply h.grow
  intro _ hh
  obtain ⟨ho,hu⟩ := Bool.and_eq_true_iff.mp hh
  have hb : (a.upper : ℝ) ≤ S := by exact_mod_cast of_decide_eq_true hu
  have hsq : x^2 ≤ 1 := by
    have hv := (ha.abs_le ht ho).trans hb
    rw [abs_mul, abs_of_pos spos, abs_of_nonneg (sq_nonneg x)] at hv
    nlinarith only [hv, spos]
  have hx : |x| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [hsq]
  have htail := evenRemainder_taylor_bound j 13 (by decide) hx
  have hp : |x|^(2*13) ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  have hfact : ((26).factorial : ℝ) ≤ ((2*13+j).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (show 26 ≤ 2*13+j by omega)
  have hfpos : (0 : ℝ) < ((2*13+j).factorial : ℝ) := by positivity
  have hb' : 2 * |x|^(2*13) / ((2*13+j).factorial : ℝ) ≤ 2 / ((26).factorial : ℝ) := by
    calc
      _ ≤ 2 / ((2*13+j).factorial : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hp]) hfpos.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hfact
  rw [abs_mul, abs_of_pos spos]
  have hn : (S : ℝ) * (2 / ((26).factorial : ℝ)) ≤ 1 := by norm_num [S, Nat.factorial]
  exact (mul_le_mul_of_nonneg_left (htail.trans hb') spos.le).trans hn

/-! ## Fast Horner Taylor models -/

def fastHorner (a : J) (f : ℕ → J) (s : ℕ) : ℕ → J
  | 0 => 0
  | n+1 => f s + a * fastHorner a f (s+1) n

theorem fastHorner_sound {a : J} {x : ℝ} (ha : Encl 0 a x)
    {f : ℕ → J} {g : ℕ → ℝ} (hf : ∀ i, Encl 0 (f i) (g i)) (s n : ℕ) :
    Encl 0 (fastHorner a f s n) (∑ i ∈ Finset.range n, x^i * g (s+i)) := by
  induction n generalizing s with
  | zero =>
    change Encl 0 (J.lit 0) _
    simpa only [Finset.range_zero, Finset.sum_empty, Int.cast_zero] using Encl.lit 0 0
  | succ n ih =>
    simp only [fastHorner, Finset.sum_range_succ', pow_zero, one_mul, add_zero]
    have h : (∑ i ∈ Finset.range n, x^(i+1) * g (s+(i+1))) =
        x * ∑ i ∈ Finset.range n, x^i * g (s+1+i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show s+(i+1)=s+1+i by omega, pow_succ]
      ring
    rw [h, add_comm (x * _) (g s)]
    exact (hf s).add (ha.mul (ih (s+1)) (by norm_num))

def expFastSmall (a : J) : J :=
  (fastHorner a (fun i => literal (1/(i.factorial : ℚ))) 0 29).grow 1
    (a.ok && decide (a.upper ≤ S))

theorem expFastSmall_sound {a : J} {x : ℝ} (ha : Encl 0 a x) :
    Encl 0 (expFastSmall a) (Real.exp x) := by
  have ht : |(0 : ℝ)| ≤ 1 := by norm_num
  unfold expFastSmall
  have h : Encl 0 (fastHorner a (fun i => literal (1/(i.factorial:ℚ))) 0 29)
      (∑ i ∈ Finset.range 29, x^i / (i.factorial:ℝ)) := by
    have h' := fastHorner_sound ha
      (g := fun i => 1/(i.factorial:ℝ))
      (fun i => by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using literal_sound (1/(i.factorial:ℚ))) 0 29
    simpa only [zero_add, mul_one_div] using h'
  apply h.grow
  intro _ hh
  obtain ⟨ho,hu⟩ := Bool.and_eq_true_iff.mp hh
  have hb : (a.upper : ℝ) ≤ S := by exact_mod_cast of_decide_eq_true hu
  have hx : |x| ≤ 1 := by
    have hv := (ha.abs_le ht ho).trans hb
    rw [abs_mul, abs_of_pos spos] at hv
    exact le_of_mul_le_mul_left (by simpa using hv) spos
  rw [abs_mul, abs_of_pos spos]
  apply (mul_le_mul_of_nonneg_left (Real.exp_bound hx (by decide : 0 < 29)) spos.le).trans
  have hp : |x|^29 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  norm_num [S, Nat.factorial]
  linarith only [hp]

def squareIter (a : J) : ℕ → J
  | 0 => a
  | n+1 =>
    let b := squareIter a n
    b * b

theorem squareIter_sound {a : J} {x : ℝ} (ha : Encl 0 a x) (n : ℕ) :
    Encl 0 (squareIter a n) (x ^ (2^n : ℕ)) := by
  induction n with
  | zero => simpa [squareIter]
  | succ n ih =>
    rw [squareIter, pow_succ (2:ℕ), pow_mul, pow_two]
    exact ih.mul ih (by norm_num)

def expFastFull (a : J) : J := squareIter (expFastSmall (a * literal (1/32))) 5

theorem expFastFull_sound {a : J} {x : ℝ} (ha : Encl 0 a x) :
    Encl 0 (expFastFull a) (Real.exp x) := by
  have scale : Encl 0 (literal (1/32)) ((1:ℝ)/32) := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using literal_sound (1/32)
  have h := squareIter_sound (expFastSmall_sound (ha.mul scale (by norm_num))) 5
  have he : Real.exp (x * (1/32)) ^ (2^5 : ℕ) = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num; ring
  exact he ▸ h

def evenFastModel (j : ℕ) (a : J) : J :=
  (fastHorner a (fun i => literal (1/((2*i+j).factorial:ℚ))) 0 13).grow 1
    (a.ok && decide (a.upper ≤ S))

theorem evenFastModel_sound (j : ℕ) {a : J} {x : ℝ} (ha : Encl 0 a (x^2)) :
    Encl 0 (evenFastModel j a) (evenRemainder j x) := by
  have ht : |(0 : ℝ)| ≤ 1 := by norm_num
  unfold evenFastModel
  have h : Encl 0 (fastHorner a (fun i => literal (1/((2*i+j).factorial:ℚ))) 0 13)
      (∑ i ∈ Finset.range 13, (x^2)^i / ((2*i+j).factorial:ℝ)) := by
    have h' := fastHorner_sound ha
      (g := fun i => 1/((2*i+j).factorial:ℝ))
      (fun i => by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using
        literal_sound (1/((2*i+j).factorial:ℚ))) 0 13
    simpa only [zero_add, mul_one_div] using h'
  apply h.grow
  intro _ hh
  obtain ⟨ho,hu⟩ := Bool.and_eq_true_iff.mp hh
  have hb : (a.upper : ℝ) ≤ S := by exact_mod_cast of_decide_eq_true hu
  have hsq : x^2 ≤ 1 := by
    have hv := (ha.abs_le ht ho).trans hb
    rw [abs_mul, abs_of_pos spos, abs_of_nonneg (sq_nonneg x)] at hv
    nlinarith only [hv, spos]
  have hx : |x| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [hsq]
  have htail := evenRemainder_taylor_bound j 13 (by decide) hx
  have hp : |x|^(2*13) ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  have hfact : ((26).factorial : ℝ) ≤ ((2*13+j).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (show 26 ≤ 2*13+j by omega)
  have hfpos : (0 : ℝ) < ((2*13+j).factorial : ℝ) := by positivity
  have hb' : 2 * |x|^(2*13) / ((2*13+j).factorial : ℝ) ≤ 2 / ((26).factorial : ℝ) := by
    calc
      _ ≤ 2 / ((2*13+j).factorial : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hp]) hfpos.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hfact
  rw [abs_mul, abs_of_pos spos]
  have hn : (S : ℝ) * (2 / ((26).factorial : ℝ)) ≤ 1 := by norm_num [S, Nat.factorial]
  exact (mul_le_mul_of_nonneg_left (htail.trans hb') spos.le).trans hn

namespace Normalized
variable (C S D : ℝ → ℝ)

def av (m v : ℝ) := m^2+v^2
def xv (l v : ℝ) := l*v
def yv (m l v : ℝ) := 4*l*m*v
def ev (m l : ℝ) := Real.exp (-l*m)
def Ev (m l v : ℝ) := Real.exp (l*(2*av m v-1))
def Hv (m l v : ℝ) := Real.exp (l*(m^2-v^2))
def rv (m l v : ℝ) := m*l*S (xv l v)-C (xv l v)
def bv (m l v : ℝ) := C (yv m l v)+2*l*av m v*S (yv m l v)
def K (m l v : ℝ) := ev m l*rv C S m l v+4*m*Ev m l v*bv C S m l v
def G (m l v : ℝ) := 4*ev m l*C (xv l v)+4*Hv m l v+2*Ev m l v*C (yv m l v)-
  6-3*Real.exp (-l/2)-Real.exp (-l)

variable
  (hC : ∀ x, HasDerivAt C (x*S x) x)
  (hS : ∀ x, HasDerivAt S (x*D x) x)

private theorem hcomp {f g : ℝ → ℝ} {a x d₁ d₂ : ℝ}
    (h₁ : HasDerivAt f d₁ x) (he : g a = x) (h₂ : HasDerivAt g d₂ a) :
    HasDerivAt (fun t => f (g t)) (d₁*d₂) a := by
  subst x
  exact h₁.comp a h₂

def Km (m l v : ℝ) :=
  ev m l*l*(S (xv l v)-rv C S m l v) +
    4*Ev m l v*((1+4*l*m^2)*bv C S m l v+
      m*((16*l^2*m*v^2+4*l*m)*S (yv m l v)+32*l^3*m*av m v*v^2*D (yv m l v)))
def Kl (m l v : ℝ) :=
  ev m l*(m*S (xv l v)+m*l^2*v^2*D (xv l v)-l*v^2*S (xv l v)-m*rv C S m l v)+
    4*m*Ev m l v*((2*av m v-1)*bv C S m l v+
      (16*l*m^2*v^2+2*av m v)*S (yv m l v)+32*l^2*m^2*av m v*v^2*D (yv m l v))
def Kw (m l v : ℝ) :=
  l^2/2*ev m l*(m*l*D (xv l v)-S (xv l v))+
    4*m*Ev m l v*(2*l*bv C S m l v+(8*l^2*m^2+2*l)*S (yv m l v)+16*l^3*m^2*av m v*D (yv m l v))
def Gm (m l v : ℝ) :=
  -4*l*ev m l*C (xv l v)+8*l*m*Hv m l v+8*l*m*Ev m l v*C (yv m l v)+
    32*l^2*m*v^2*Ev m l v*S (yv m l v)
def Gl (m l v : ℝ) :=
  4*ev m l*(l*v^2*S (xv l v)-m*C (xv l v))+4*(m^2-v^2)*Hv m l v+
    2*Ev m l v*((2*av m v-1)*C (yv m l v)+16*l*m^2*v^2*S (yv m l v))+
    (3/2)*Real.exp (-l/2)+Real.exp (-l)
def Gw (m l v : ℝ) :=
  2*l^2*ev m l*S (xv l v)-4*l*Hv m l v+4*l*Ev m l v*C (yv m l v)+
    16*l^2*m^2*Ev m l v*S (yv m l v)

include hC hS in
theorem hasDerivAt_Km (m l v : ℝ) :
    HasDerivAt (fun t => K C S t l v) (Km C S D m l v) m := by
  have hm := hasDerivAt_id' m
  have hl := hasDerivAt_const m l
  have hv := hasDerivAt_const m v
  have hA := ((hm.pow 2).add (hv.pow 2))
  have hx := (hl.mul hv)
  have hy := ((((hasDerivAt_const m (4:ℝ)).mul hl).mul hm).mul hv)
  have he := ((hl.neg.mul hm).exp)
  have hee := ((hl.mul (((hasDerivAt_const m (2:ℝ)).mul hA).sub (hasDerivAt_const m (1:ℝ)))).exp)
  have hcx := (hcomp (hC (xv l v)) (by rfl) hx)
  have hsx := (hcomp (hS (xv l v)) (by rfl) hx)
  have hcy := (hcomp (hC (yv m l v)) (by rfl) hy)
  have hsy := (hcomp (hS (yv m l v)) (by rfl) hy)
  have hr := (((hm.mul hl).mul hsx).sub hcx)
  have hbb := (hcy.add ((((hasDerivAt_const m (2:ℝ)).mul hl).mul hA).mul hsy))
  have hkk := ((he.mul hr).add ((((hasDerivAt_const m (4:ℝ)).mul hm).mul hee).mul hbb))
  convert hkk using 1
  · funext t
    simp only [K, ev, Ev, rv, bv, xv, yv, av, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
  · simp only [Km, ev, Ev, rv, bv, xv, yv, av, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
    ring_nf

include hC hS in
theorem hasDerivAt_Kl (m l v : ℝ) :
    HasDerivAt (fun t => K C S m t v) (Kl C S D m l v) l := by
  have hm := hasDerivAt_const l m
  have hl := hasDerivAt_id' l
  have hv := hasDerivAt_const l v
  have hA := ((hm.pow 2).add (hv.pow 2))
  have hx := (hl.mul hv)
  have hy := ((((hasDerivAt_const l (4:ℝ)).mul hl).mul hm).mul hv)
  have he := ((hl.neg.mul hm).exp)
  have hee := ((hl.mul (((hasDerivAt_const l (2:ℝ)).mul hA).sub (hasDerivAt_const l (1:ℝ)))).exp)
  have hcx := (hcomp (hC (xv l v)) (by rfl) hx)
  have hsx := (hcomp (hS (xv l v)) (by rfl) hx)
  have hcy := (hcomp (hC (yv m l v)) (by rfl) hy)
  have hsy := (hcomp (hS (yv m l v)) (by rfl) hy)
  have hr := (((hm.mul hl).mul hsx).sub hcx)
  have hbb := (hcy.add ((((hasDerivAt_const l (2:ℝ)).mul hl).mul hA).mul hsy))
  have hkk := ((he.mul hr).add ((((hasDerivAt_const l (4:ℝ)).mul hm).mul hee).mul hbb))
  convert hkk using 1
  · funext t
    simp only [K, ev, Ev, rv, bv, xv, yv, av, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
  · simp only [Kl, ev, Ev, rv, bv, xv, yv, av, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
    ring_nf

include hC hS in
theorem hasDerivAt_Kv (m l v : ℝ) :
    HasDerivAt (fun t => K C S m l t) (2*v*(Kw C S D m l v)) v := by
  have hm := hasDerivAt_const v m
  have hl := hasDerivAt_const v l
  have hv := hasDerivAt_id' v
  have hA := ((hm.pow 2).add (hv.pow 2))
  have hx := (hl.mul hv)
  have hy := ((((hasDerivAt_const v (4:ℝ)).mul hl).mul hm).mul hv)
  have he := ((hl.neg.mul hm).exp)
  have hee := ((hl.mul (((hasDerivAt_const v (2:ℝ)).mul hA).sub (hasDerivAt_const v (1:ℝ)))).exp)
  have hcx := (hcomp (hC (xv l v)) (by rfl) hx)
  have hsx := (hcomp (hS (xv l v)) (by rfl) hx)
  have hcy := (hcomp (hC (yv m l v)) (by rfl) hy)
  have hsy := (hcomp (hS (yv m l v)) (by rfl) hy)
  have hr := (((hm.mul hl).mul hsx).sub hcx)
  have hbb := (hcy.add ((((hasDerivAt_const v (2:ℝ)).mul hl).mul hA).mul hsy))
  have hkk := ((he.mul hr).add ((((hasDerivAt_const v (4:ℝ)).mul hm).mul hee).mul hbb))
  convert hkk using 1
  · funext t
    simp only [K, ev, Ev, rv, bv, xv, yv, av, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
  · simp only [Kw, ev, Ev, bv, xv, yv, av, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
    ring_nf

include hC in
theorem hasDerivAt_Gm (m l v : ℝ) :
    HasDerivAt (fun t => G C t l v) (Gm C S m l v) m := by
  have hm := hasDerivAt_id' m
  have hl := hasDerivAt_const m l
  have hv := hasDerivAt_const m v
  have hA := ((hm.pow 2).add (hv.pow 2))
  have hx := (hl.mul hv)
  have hy := ((((hasDerivAt_const m (4:ℝ)).mul hl).mul hm).mul hv)
  have he := ((hl.neg.mul hm).exp)
  have hee := ((hl.mul (((hasDerivAt_const m (2:ℝ)).mul hA).sub (hasDerivAt_const m (1:ℝ)))).exp)
  have hh := ((hl.mul ((hm.pow 2).sub (hv.pow 2))).exp)
  have hcx := (hcomp (hC (xv l v)) (by rfl) hx)
  have hcy := (hcomp (hC (yv m l v)) (by rfl) hy)
  have hexlo := ((hl.neg.mul ((hasDerivAt_const m (1:ℝ)).div_const 2)).exp)
  have hexhi := (hl.neg.exp)
  have hgg := ((((((((hasDerivAt_const m (4:ℝ)).mul he).mul hcx).add ((hasDerivAt_const m (4:ℝ)).mul hh)).add (((hasDerivAt_const m (2:ℝ)).mul hee).mul hcy)).sub (hasDerivAt_const m (6:ℝ))).sub ((hasDerivAt_const m (3:ℝ)).mul hexlo)).sub hexhi)
  convert hgg using 1
  · funext t
    simp only [G, ev, Ev, Hv, xv, yv, av, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
    ring_nf
  · simp only [Gm, ev, Ev, Hv, xv, yv, av, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
    ring_nf

include hC in
theorem hasDerivAt_Gl (m l v : ℝ) :
    HasDerivAt (fun t => G C m t v) (Gl C S m l v) l := by
  have hm := hasDerivAt_const l m
  have hl := hasDerivAt_id' l
  have hv := hasDerivAt_const l v
  have hA := ((hm.pow 2).add (hv.pow 2))
  have hx := (hl.mul hv)
  have hy := ((((hasDerivAt_const l (4:ℝ)).mul hl).mul hm).mul hv)
  have he := ((hl.neg.mul hm).exp)
  have hee := ((hl.mul (((hasDerivAt_const l (2:ℝ)).mul hA).sub (hasDerivAt_const l (1:ℝ)))).exp)
  have hh := ((hl.mul ((hm.pow 2).sub (hv.pow 2))).exp)
  have hcx := (hcomp (hC (xv l v)) (by rfl) hx)
  have hcy := (hcomp (hC (yv m l v)) (by rfl) hy)
  have hexlo := ((hl.neg.mul ((hasDerivAt_const l (1:ℝ)).div_const 2)).exp)
  have hexhi := (hl.neg.exp)
  have hgg := ((((((((hasDerivAt_const l (4:ℝ)).mul he).mul hcx).add ((hasDerivAt_const l (4:ℝ)).mul hh)).add (((hasDerivAt_const l (2:ℝ)).mul hee).mul hcy)).sub (hasDerivAt_const l (6:ℝ))).sub ((hasDerivAt_const l (3:ℝ)).mul hexlo)).sub hexhi)
  convert hgg using 1
  · funext t
    simp only [G, ev, Ev, Hv, xv, yv, av, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
    ring_nf
  · simp only [Gl, ev, Ev, Hv, xv, yv, av, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
    ring_nf

include hC in
theorem hasDerivAt_Gv (m l v : ℝ) :
    HasDerivAt (fun t => G C m l t) (2*v*(Gw C S m l v)) v := by
  have hm := hasDerivAt_const v m
  have hl := hasDerivAt_const v l
  have hv := hasDerivAt_id' v
  have hA := ((hm.pow 2).add (hv.pow 2))
  have hx := (hl.mul hv)
  have hy := ((((hasDerivAt_const v (4:ℝ)).mul hl).mul hm).mul hv)
  have he := ((hl.neg.mul hm).exp)
  have hee := ((hl.mul (((hasDerivAt_const v (2:ℝ)).mul hA).sub (hasDerivAt_const v (1:ℝ)))).exp)
  have hh := ((hl.mul ((hm.pow 2).sub (hv.pow 2))).exp)
  have hcx := (hcomp (hC (xv l v)) (by rfl) hx)
  have hcy := (hcomp (hC (yv m l v)) (by rfl) hy)
  have hexlo := ((hl.neg.mul ((hasDerivAt_const v (1:ℝ)).div_const 2)).exp)
  have hexhi := (hl.neg.exp)
  have hgg := ((((((((hasDerivAt_const v (4:ℝ)).mul he).mul hcx).add ((hasDerivAt_const v (4:ℝ)).mul hh)).add (((hasDerivAt_const v (2:ℝ)).mul hee).mul hcy)).sub (hasDerivAt_const v (6:ℝ))).sub ((hasDerivAt_const v (3:ℝ)).mul hexlo)).sub hexhi)
  convert hgg using 1
  · funext t
    simp only [G, ev, Ev, Hv, xv, yv, av, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
    ring_nf
  · simp only [Gw, ev, Ev, Hv, xv, yv, av, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
    ring_nf


theorem G_eq_gap (hcosh : ∀ x, C x = Real.cosh x) (m l v : ℝ) :
    G C m l v = gap l (m-v,m+v) := by
  have h₁ : l * -(m-v) = -l*m+l*v := by ring
  have h₂ : l * -(m+v) = -l*m+ -(l*v) := by ring
  have h₃ : l*(2*(m-v)^2-1) = l*(2*(m^2+v^2)-1)+ -(4*l*m*v) := by ring
  have h₄ : l*(2*(m+v)^2-1) = l*(2*(m^2+v^2)-1)+4*l*m*v := by ring
  have h₅ : l*((m-v)*(m+v)) = l*(m^2-v^2) := by ring
  unfold G ev Ev Hv xv yv av gap energyAt familyEnergy Foundation.depthEnergy endpoint gaussian
  dsimp only
  rw [h₁,h₂,h₃,h₄,h₅]
  simp only [hcosh, Real.cosh_eq, Real.exp_add]
  ring_nf
  simp only [Real.exp_zero]
  ring

theorem K_eq_kernel (hcosh : ∀ x, C x = Real.cosh x)
    (hsinh : ∀ x, x*S x = Real.sinh x) (hzero : S 0 = 1) (m l v : ℝ) :
    K C S m l v = kernel l (m-v,m+v) := by
  by_cases hv : v = 0
  · subst v
    simp [K, kernel, k, ev, rv, bv, Ev, xv, yv, av, hzero, hcosh, gaussian, mul_neg]
    ring
  have hne : m-v ≠ m+v := by intro hz; apply hv; linarith only [hz]
  unfold kernel
  dsimp only
  rw [ite_eq_right hne]
  have hd : m+v-(m-v) ≠ 0 := by intro hz; apply hv; linarith only [hz] 
  apply (eq_div_iff hd).mpr
  have hx := hsinh (l*v)
  have hy := hsinh (4*l*m*v)
  rw [Real.sinh_eq] at hx hy
  have h₁ : l * -(m-v) = -l*m+l*v := by ring
  have h₂ : l * -(m+v) = -l*m+ -(l*v) := by ring
  have h₃ : l*(2*(m-v)^2-1) = l*(2*(m^2+v^2)-1)+ -(4*l*m*v) := by ring
  have h₄ : l*(2*(m+v)^2-1) = l*(2*(m^2+v^2)-1)+4*l*m*v := by ring
  unfold K ev rv bv Ev xv yv av h gaussian
  rw [h₁,h₂,h₃,h₄]
  simp only [hcosh, Real.cosh_eq, Real.exp_add]
  linear_combination (2*m*Real.exp (-l*m))*hx +
    (4*(m^2+v^2)*Real.exp (l*(2*(m^2+v^2)-1)))*hy


/-- Normalized root equations expressed in the nonnegative squared gap coordinate. -/
def Fcoord (m l w : ℝ) := K C S m l (Real.sqrt w)
def Gcoord (m l w : ℝ) := G C m l (Real.sqrt w)
def Fcoord_m (m l w : ℝ) := Km C S D m l (Real.sqrt w)
def Fcoord_l (m l w : ℝ) := Kl C S D m l (Real.sqrt w)
def Fcoord_w (m l w : ℝ) := Kw C S D m l (Real.sqrt w)
def Gcoord_m (m l w : ℝ) := Gm C S m l (Real.sqrt w)
def Gcoord_l (m l w : ℝ) := Gl C S m l (Real.sqrt w)
def Gcoord_w (m l w : ℝ) := Gw C S m l (Real.sqrt w)

include hC hS in
theorem hasDerivAt_Fcoord_m (m l w : ℝ) :
    HasDerivAt (fun x => Fcoord C S x l w) (Fcoord_m C S D m l w) m :=
  hasDerivAt_Km C S D hC hS m l (Real.sqrt w)

include hC hS in
theorem hasDerivAt_Fcoord_l (m l w : ℝ) :
    HasDerivAt (fun x => Fcoord C S m x w) (Fcoord_l C S D m l w) l :=
  hasDerivAt_Kl C S D hC hS m l (Real.sqrt w)

include hC in
theorem hasDerivAt_Gcoord_m (m l w : ℝ) :
    HasDerivAt (fun x => Gcoord C x l w) (Gcoord_m C S m l w) m :=
  hasDerivAt_Gm C S hC m l (Real.sqrt w)

include hC in
theorem hasDerivAt_Gcoord_l (m l w : ℝ) :
    HasDerivAt (fun x => Gcoord C m x w) (Gcoord_l C S m l w) l :=
  hasDerivAt_Gl C S hC m l (Real.sqrt w)

include hC hS in
theorem hasDerivAt_Fcoord_w (m l w : ℝ) (hw : 0 < w) :
    HasDerivAt (Fcoord C S m l) (Fcoord_w C S D m l w) w := by
  have h := (hasDerivAt_Kv C S D hC hS m l (Real.sqrt w)).comp w (Real.hasDerivAt_sqrt hw.ne')
  have he : 2 * Real.sqrt w * Kw C S D m l (Real.sqrt w) *
      (1 / (2 * Real.sqrt w)) = Fcoord_w C S D m l w := by
    unfold Fcoord_w
    have hs := (Real.sqrt_pos.mpr hw).ne'
    field_simp
  rw [he] at h
  exact h

include hC in
theorem hasDerivAt_Gcoord_w (m l w : ℝ) (hw : 0 < w) :
    HasDerivAt (Gcoord C m l) (Gcoord_w C S m l w) w := by
  have h := (hasDerivAt_Gv C S hC m l (Real.sqrt w)).comp w (Real.hasDerivAt_sqrt hw.ne')
  have he : 2 * Real.sqrt w * Gw C S m l (Real.sqrt w) *
      (1 / (2 * Real.sqrt w)) = Gcoord_w C S m l w := by
    unfold Gcoord_w
    have hs := (Real.sqrt_pos.mpr hw).ne'
    field_simp
  rw [he] at h
  exact h

include hC hS in
theorem continuous_Fcoord_w (m l : ℝ) : Continuous (Fcoord C S m l) :=
  (continuous_iff_continuousAt.mpr (fun v => (hasDerivAt_Kv C S D hC hS m l v).continuousAt)).comp Real.continuous_sqrt

include hC in
theorem continuous_Gcoord_w (m l : ℝ) : Continuous (Gcoord C m l) :=
  (continuous_iff_continuousAt.mpr (fun v => (hasDerivAt_Gv C S hC m l v).continuousAt)).comp Real.continuous_sqrt

include hC hS in
theorem boundaryBeta_eq_normalized (hcosh : ∀ x, C x = Real.cosh x)
    (hsinh : ∀ x, x * S x = Real.sinh x) (hzero : S 0 = 1) (m l w : ℝ) :
    boundaryBeta (m-Real.sqrt w,m+Real.sqrt w) l =
      - Gcoord_l C S m l w / (l * Fcoord_l C S D m l w) := by
  have hkernel : (fun x => kernel x (m-Real.sqrt w,m+Real.sqrt w)) = fun x => Fcoord C S m x w := by
    funext x
    exact (K_eq_kernel C S hcosh hsinh hzero m x (Real.sqrt w)).symm
  have hgap : (fun x => gap x (m-Real.sqrt w,m+Real.sqrt w)) = fun x => Gcoord C m x w := by
    funext x
    exact (G_eq_gap C hcosh m x (Real.sqrt w)).symm
  rw [boundaryBeta,hkernel,hgap,
    (hasDerivAt_Fcoord_l C S D hC hS m l w).deriv,(hasDerivAt_Gcoord_l C S hC m l w).deriv]

end Normalized

private inductive Expr where
  | const : ℚ → Expr
  | var : Fin 4 → Expr
  | add : Expr → Expr → Expr
  | neg : Expr → Expr
  | mul : Expr → Expr → Expr
  | pow : Expr → ℕ → Expr
  | exp : Expr → Expr
  | cs : ℕ → Expr → Expr

private instance (n : ℕ) : OfNat Expr n := ⟨Expr.const n⟩
private instance : Add Expr := ⟨Expr.add⟩
private instance : Neg Expr := ⟨Expr.neg⟩
private instance : Sub Expr := ⟨fun x y => x + -y⟩
private instance : Mul Expr := ⟨Expr.mul⟩
private instance : Pow Expr ℕ := ⟨Expr.pow⟩

private def Expr.real (xs : Fin 4 → ℝ) : Expr → ℝ
  | .const q => q
  | .var i => xs i
  | .add e f => e.real xs + f.real xs
  | .neg e => -e.real xs
  | .mul e f => e.real xs * f.real xs
  | .pow e n => (e.real xs) ^ n
  | .exp e => Real.exp (e.real xs)
  | .cs j e => evenRemainder j (e.real xs * Real.sqrt (xs 2))

@[simp] private theorem Expr.real_const (xs : Fin 4 → ℝ) (q : ℚ) :
    (Expr.const q).real xs = (q : ℝ) := rfl
@[simp] private theorem Expr.real_var (xs : Fin 4 → ℝ) (i : Fin 4) :
    (Expr.var i).real xs = xs i := rfl
@[simp] private theorem Expr.real_add (xs : Fin 4 → ℝ) (e f : Expr) :
    (e + f).real xs = e.real xs + f.real xs := rfl
@[simp] private theorem Expr.real_neg (xs : Fin 4 → ℝ) (e : Expr) :
    (-e).real xs = -e.real xs := rfl
@[simp] private theorem Expr.real_sub (xs : Fin 4 → ℝ) (e f : Expr) :
    (e - f).real xs = e.real xs - f.real xs := rfl
@[simp] private theorem Expr.real_mul (xs : Fin 4 → ℝ) (e f : Expr) :
    (e * f).real xs = e.real xs * f.real xs := rfl
@[simp] private theorem Expr.real_nat (xs : Fin 4 → ℝ) (n : ℕ) :
    (OfNat.ofNat n : Expr).real xs = (n : ℝ) := by
  change ((n : ℚ) : ℝ) = n
  simp

@[simp] private theorem Expr.real_0 (xs : Fin 4 → ℝ) :
    (0 : Expr).real xs = 0 := by
  change ((0 : ℚ) : ℝ) = 0
  norm_num
@[simp] private theorem Expr.real_1 (xs : Fin 4 → ℝ) :
    (1 : Expr).real xs = 1 := by
  change ((1 : ℚ) : ℝ) = 1
  norm_num
@[simp] private theorem Expr.real_2 (xs : Fin 4 → ℝ) :
    (2 : Expr).real xs = 2 := by
  change ((2 : ℚ) : ℝ) = 2
  norm_num
@[simp] private theorem Expr.real_3 (xs : Fin 4 → ℝ) :
    (3 : Expr).real xs = 3 := by
  change ((3 : ℚ) : ℝ) = 3
  norm_num
@[simp] private theorem Expr.real_4 (xs : Fin 4 → ℝ) :
    (4 : Expr).real xs = 4 := by
  change ((4 : ℚ) : ℝ) = 4
  norm_num
@[simp] private theorem Expr.real_6 (xs : Fin 4 → ℝ) :
    (6 : Expr).real xs = 6 := by
  change ((6 : ℚ) : ℝ) = 6
  norm_num

@[simp] private theorem Expr.real_exp (xs : Fin 4 → ℝ) (e : Expr) :
    e.exp.real xs = Real.exp (e.real xs) := rfl

@[simp] private theorem Expr.real_8 (xs : Fin 4 → ℝ) :
    (8 : Expr).real xs = 8 := by
  change ((8 : ℚ) : ℝ) = 8
  norm_num
@[simp] private theorem Expr.real_16 (xs : Fin 4 → ℝ) :
    (16 : Expr).real xs = 16 := by
  change ((16 : ℚ) : ℝ) = 16
  norm_num
@[simp] private theorem Expr.real_32 (xs : Fin 4 → ℝ) :
    (32 : Expr).real xs = 32 := by
  change ((32 : ℚ) : ℝ) = 32
  norm_num
@[simp] private theorem Expr.real_40 (xs : Fin 4 → ℝ) :
    (40 : Expr).real xs = 40 := by
  change ((40 : ℚ) : ℝ) = 40
  norm_num

@[simp] private theorem Expr.real_pow (xs : Fin 4 → ℝ) (e : Expr) (n : ℕ) :
    (e ^ n).real xs = e.real xs ^ n := rfl

private def Expr.interval (xs : Fin 4 → J) : Expr → J
  | .const q => literal q
  | .var i => xs i
  | .add e f => e.interval xs + f.interval xs
  | .neg e => -e.interval xs
  | .mul e f => e.interval xs * f.interval xs
  | .pow e n => (e.interval xs).pow n
  | .exp e => expFastFull (e.interval xs)
  | .cs j e => evenFastModel j ((e.interval xs).pow 2 * xs 2)

private theorem Expr.sound (e : Expr) (xs : Fin 4 → ℝ) (bs : Fin 4 → J)
    (hxs : ∀ i, Encl 0 (bs i) (xs i)) (hw : 0 ≤ xs 2) : Encl 0 (e.interval bs) (e.real xs) := by
  have ht : |(0 : ℝ)| ≤ 1 := by norm_num
  induction e with
  | const q => exact literal_sound q
  | var i => exact hxs i
  | add e f he hf => exact he.add hf
  | neg e he => exact he.neg
  | mul e f he hf => exact he.mul hf ht
  | pow e n he => exact he.pow ht n
  | exp e he => exact expFastFull_sound he
  | cs j e he =>
    have hs : (e.real xs * Real.sqrt (xs 2))^2 = (e.real xs)^2 * xs 2 := by
      rw [mul_pow, Real.sq_sqrt hw]
    apply evenFastModel_sound
    rw [hs]
    exact (he.pow ht 2).mul (hxs 2) ht


@[simp] private theorem Expr.real_cs (xs : Fin 4 → ℝ) (j : ℕ) (e : Expr) :
    (Expr.cs j e).real xs = evenRemainder j (e.real xs * Real.sqrt (xs 2)) := rfl

private def M : Expr := .var 0
private def L : Expr := .var 1
private def W : Expr := .var 2
private def A : Expr := M^2+W
private def ex : Expr := (-L*M).exp
private def ey : Expr := (L*(2*A-1)).exp
private def ez : Expr := (L*(M^2-W)).exp
private def Cx : Expr := .cs 0 L
private def Sx : Expr := .cs 1 L
private def Dx : Expr := .cs 2 L - .cs 3 L
private def Cy : Expr := .cs 0 (4*L*M)
private def Sy : Expr := .cs 1 (4*L*M)
private def Dy : Expr := .cs 2 (4*L*M) - .cs 3 (4*L*M)
private def R : Expr := M*L*Sx-Cx
private def B : Expr := Cy+2*L*A*Sy
private def fK : Expr := ex*R+4*M*ey*B
private def fG : Expr := 4*ex*Cx+4*ez+2*ey*Cy-6-3*(Expr.const (-1/2)*L).exp-(-L).exp
private def fKm : Expr := ex*L*(Sx-R)+
  4*ey*((1+4*L*M^2)*B+M*((16*L^2*M*W+4*L*M)*Sy+32*L^3*M*A*W*Dy))
private def fKl : Expr := ex*(M*Sx+M*L^2*W*Dx-L*W*Sx-M*R)+
  4*M*ey*((2*A-1)*B+(16*L*M^2*W+2*A)*Sy+32*L^2*M^2*A*W*Dy)
private def fKw : Expr := Expr.const (1/2)*L^2*ex*(M*L*Dx-Sx)+
  4*M*ey*(2*L*B+(8*L^2*M^2+2*L)*Sy+16*L^3*M^2*A*Dy)
private def fGm : Expr := -4*L*ex*Cx+8*L*M*ez+8*L*M*ey*Cy+32*L^2*M*W*ey*Sy
private def fGl : Expr := 4*ex*(L*W*Sx-M*Cx)+4*(M^2-W)*ez+
  2*ey*((2*A-1)*Cy+16*L*M^2*W*Sy)+Expr.const (3/2)*(Expr.const (-1/2)*L).exp+(-L).exp
private def fGw : Expr := 2*L^2*ex*Sx-4*L*ez+4*L*ey*Cy+16*L^2*M^2*ey*Sy

private def fieldExpr : Fin 8 → Expr := ![fK,fG,fKm,fKl,fKw,fGm,fGl,fGw]
private def C : ℝ → ℝ := evenRemainder 0
private def C1 : ℝ → ℝ := evenRemainder 1
private def D : ℝ → ℝ := fun x => evenRemainder 2 x-evenRemainder 3 x
private def fieldReal (m l w : ℝ) : Fin 8 → ℝ :=
  ![Normalized.Fcoord C C1 m l w, Normalized.Gcoord C m l w,
    Normalized.Fcoord_m C C1 D m l w, Normalized.Fcoord_l C C1 D m l w,
    Normalized.Fcoord_w C C1 D m l w, Normalized.Gcoord_m C C1 m l w,
    Normalized.Gcoord_l C C1 m l w, Normalized.Gcoord_w C C1 m l w]
private def rootValues (m l w : ℝ) : Fin 4 → ℝ := ![m,l,w,0]
private theorem real_fields (m l w : ℝ) (hw : 0 ≤ w) (i : Fin 8) :
    (fieldExpr i).real (rootValues m l w) = fieldReal m l w i := by
  fin_cases i <;>
    simp [fieldExpr, fieldReal, fK, fG, fKm, fKl, fKw, fGm, fGl, fGw,
      ex, ey, ez, R, B, Cx, Sx, Dx, Cy, Sy, Dy, A, M, L, W, rootValues,
      Normalized.Fcoord, Normalized.Gcoord, Normalized.Fcoord_m, Normalized.Fcoord_l,
      Normalized.Fcoord_w, Normalized.Gcoord_m, Normalized.Gcoord_l, Normalized.Gcoord_w,
      Normalized.K, Normalized.G, Normalized.Km, Normalized.Kl, Normalized.Kw,
      Normalized.Gm, Normalized.Gl, Normalized.Gw, Normalized.ev, Normalized.Ev,
      Normalized.Hv, Normalized.xv, Normalized.yv, Normalized.rv, Normalized.bv,
      Normalized.av, C, C1, D, Real.sq_sqrt hw] <;> ring_nf <;> simp

private def rootBoxes (ml mh ll lh wl wh : ℚ) : Fin 4 → J :=
  ![box ml mh,box ll lh,box wl wh,0]
private theorem rootBoxes_sound (ml mh ll lh wl wh : ℚ) (m l w : ℝ)
    (hm : m ∈ Icc (ml : ℝ) (mh : ℝ)) (hl : l ∈ Icc (ll : ℝ) (lh : ℝ))
    (hw : w ∈ Icc (wl : ℝ) (wh : ℝ)) :
    ∀ i, Encl 0 (rootBoxes ml mh ll lh wl wh i) (rootValues m l w i) := by
  intro i
  fin_cases i
  · exact box_sound ml mh m hm
  · exact box_sound ll lh l hl
  · exact box_sound wl wh w hw
  · exact Encl.lit 0 0
private theorem field_sound (ml mh ll lh wl wh : ℚ) (m l w : ℝ)
    (hm : m ∈ Icc (ml : ℝ) (mh : ℝ)) (hl : l ∈ Icc (ll : ℝ) (lh : ℝ))
    (hw : w ∈ Icc (wl : ℝ) (wh : ℝ)) (hw0 : 0 ≤ w) (i : Fin 8) :
    Encl 0 ((fieldExpr i).interval (rootBoxes ml mh ll lh wl wh)) (fieldReal m l w i) := by
  rw [← real_fields m l w hw0 i]
  exact (fieldExpr i).sound _ _ (rootBoxes_sound ml mh ll lh wl wh m l w hm hl hw) hw0

/-! ## Exterior polynomial derivatives and support sign changes -/

noncomputable def DS (m : ℕ) (u v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, ((m-1-j : ℕ) : ℝ) * u^(m-2-j) * v^j

theorem powerSum_hasDerivAt (m : ℕ) (u v : ℝ) :
    HasDerivAt (fun x => powerSum m x v) (DS m u v) u := by
  unfold powerSum DS
  apply HasDerivAt.fun_sum
  intro j _
  have hh : m - 1 - j - 1 = m - 2 - j := by omega
  simpa only [hh, mul_one, Pi.pow_apply] using (((hasDerivAt_id' u).pow (m-1-j)).mul_const (v^j))

theorem DS_nonneg (m : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ DS m u v := by
  unfold DS
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem powerSum_le (m : ℕ) {u v U : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huU : u ≤ U) (hvU : v ≤ U) :
    powerSum m u v ≤ (m : ℝ) * U^(m-1) := by
  unfold powerSum
  calc
    _ ≤ ∑ _j ∈ Finset.range m, U^(m-1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show m-1 = (m-1-j)+j by omega, pow_add]
      -- Restore the original exponent on the left, which the rewrite also touches.
      have h : m - 1 - j + j - j = m - 1 - j := by omega
      rw [h]
      exact mul_le_mul (pow_le_pow_left₀ hu huU _) (pow_le_pow_left₀ hv hvU _)
        (pow_nonneg hv _) (pow_nonneg (hu.trans huU) _)
    _ = _ := by simp

theorem DS_le (m : ℕ) {u v U : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huU : u ≤ U) (hvU : v ≤ U) :
    DS m u v ≤ (m : ℝ) * (↑(m-1 : ℕ) : ℝ) / 2 * U^(m-2) := by
  unfold DS
  calc
    _ ≤ ∑ j ∈ Finset.range m, ((m-1-j : ℕ) : ℝ) * U^(m-2) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      by_cases hz : m - 1 - j = 0
      · simp [hz]
      · have hd : (m-2-j)+j = m-2 := by omega
        rw [mul_assoc, show U^(m-2) = U^(m-2-j) * U^j by rw [← pow_add, hd]]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ hu huU _) (pow_le_pow_left₀ hv hvU _)
            (pow_nonneg hv _) (pow_nonneg (hu.trans huU) _)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      have hreflect := Finset.sum_range_reflect (fun j : ℕ => (j : ℝ)) m
      rw [hreflect]
      have hh := Finset.sum_range_id_mul_two m
      have hh' : (∑ j ∈ Finset.range m, (j : ℝ)) * 2 = (m : ℝ) * (↑(m-1 : ℕ) : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using congrArg (fun k : ℕ => (k : ℝ)) hh
      linarith


noncomputable def kernelA (n : ℕ) (a b : ℝ) : ℝ :=
  powerSum (n-1) (1-a) (1-b) - a*DS (n-1) (1-a) (1-b) +
    2*powerSum n (2*a^2) (2*b^2) + 8*a*(a+b)*DS n (2*a^2) (2*b^2)

theorem kernel_hasDerivAt (n : ℕ) (a b : ℝ) :
    HasDerivAt (fun x => momentKernel n (x,b)) (kernelA n a b) a := by
  have hx := hasDerivAt_id' a
  have hu := hx.const_sub 1
  have hA := (hx.pow 2).const_mul 2
  have hc₁ : HasDerivAt (fun x => powerSum (n-1) (1-x) (1-b))
      (DS (n-1) (1-a) (1-b) * (-1)) a :=
    (powerSum_hasDerivAt (n-1) (1-a) (1-b)).comp a hu
  have ha' : HasDerivAt (fun x : ℝ => 2*x^2) (2 * ((2:ℝ)*a^(2-1)*1)) a := hA
  have hc₂ : HasDerivAt (fun x => powerSum n (2*x^2) (2*b^2))
      (DS n (2*a^2) (2*b^2) * (2 * ((2:ℝ)*a^(2-1)*1))) a := by
    have hf : HasDerivAt (fun x => powerSum n x (2*b^2)) (DS n (2*a^2) (2*b^2)) ((fun x : ℝ => 2*x^2) a) :=
      powerSum_hasDerivAt n (2*a^2) (2*b^2)
    exact hf.comp a ha'
  have h₁ := hx.mul hc₁
  have h₂ := ((hx.add_const b).const_mul 2).mul hc₂
  convert (h₁.sub_const ((1-b)^(n-1))).add h₂ using 1
  · funext t
    simp only [momentKernel, Pi.add_apply, Pi.mul_apply]
  · unfold kernelA
    ring

noncomputable def exteriorD (n : ℕ) (a b beta : ℝ) : ℝ :=
  -2*(1-a)^(n-1)+4*b*(1+a*b)^(n-1)+4*a*(2*a^2)^(n-1) -
  2*momentKernel n (a,b) + beta*kernelA n a b

theorem exterior_hasDerivAt (n : ℕ) (a b beta : ℝ) :
    HasDerivAt (fun x => coeff n (x,b) (beta - 2*(x-a))) ((n : ℝ)*exteriorD n a b beta) a := by
  have hx := hasDerivAt_id' a
  have hu := ((hx.const_sub 1).pow n).const_mul 2
  have hZ := (((hx.mul_const b).const_add 1).pow n).const_mul 4
  have hA := ((hx.pow 2).const_mul 2).pow n
  have hbe := ((hx.sub_const a).const_mul 2).const_sub beta
  have hk := (hbe.mul_const (n : ℝ)).mul (kernel_hasDerivAt n a b)
  have hh := ((((hu.add_const (2*(1-b)^n)).add hZ).add hA).add_const ((2*b^2)^n)).sub_const (momentAt n endpoint)
  convert hh.add hk using 1
  · funext t
    simp only [coeff, shiftedMoment, momentAt, familyEnergy, Foundation.depthEnergy, Pi.add_apply, Pi.pow_apply,
      Pi.mul_apply]
    ring_nf
  · unfold exteriorD
    simp only [Pi.pow_apply]
    ring


theorem exteriorD_lower {n : ℕ} {a b beta U V : ℝ}
    (hn : 3 ≤ n) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) (hbeta : 0 ≤ beta)
    (huU : 1-a ≤ U) (hvU : 1-b ≤ U) (hAV : 2*a^2 ≤ V) (hBV : 2*b^2 ≤ V) :
    4*b*(1+a*b)^(n-1) - 2*U^(n-1) -
      2*a*((n : ℝ)-1)*U^(n-2) - 4*(a+b)*(n : ℝ)*V^(n-1) -
      beta*a*((n : ℝ)-1)*((n : ℝ)-2)/2*U^(n-3) ≤ exteriorD n a b beta := by
  have hb0 := ha.trans hab
  have hu : 0 ≤ 1-a := by linarith
  have hv : 0 ≤ 1-b := by linarith
  have hA : 0 ≤ 2*a^2 := by positivity
  have hB : 0 ≤ 2*b^2 := by positivity
  have hSu := powerSum_le (n-1) hu hv huU hvU
  have hSv := powerSum_le n hA hB hAV hBV
  have hD := DS_le (n-1) hu hv huU hvU
  have hSu0 : 0 ≤ powerSum (n-1) (1-a) (1-b) := by
    unfold powerSum; exact Finset.sum_nonneg fun _ _ => by positivity
  have hSv0 : 0 ≤ powerSum n (2*a^2) (2*b^2) := by
    unfold powerSum; exact Finset.sum_nonneg fun _ _ => by positivity
  have hDv0 := DS_nonneg n hA hB
  have hcast1 : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hcast2 : ((n-1-1 : ℕ) : ℝ) = (n : ℝ)-2 := by
    rw [show n-1-1=n-2 by omega, Nat.cast_sub (by omega)]
    norm_num
  rw [hcast1, show n-1-1=n-2 by omega] at hSu
  rw [hcast1,hcast2,show n-1-2=n-3 by omega] at hD
  have hK : momentKernel n (a,b) ≤
      a*((n : ℝ)-1)*U^(n-2) + 2*(a+b)*(n : ℝ)*V^(n-1) := by
    unfold momentKernel
    dsimp only
    have h1 := mul_le_mul_of_nonneg_left hSu ha
    have h2 := mul_le_mul_of_nonneg_left hSv (show 0 ≤ 2*(a+b) by positivity)
    linarith only [h1, h2, pow_nonneg hv (n-1)]
  have hKA : -(a*((n : ℝ)-1)*((n : ℝ)-2)/2*U^(n-3)) ≤ kernelA n a b := by
    unfold kernelA
    have h1 := mul_le_mul_of_nonneg_left hD ha
    have h2 : 0 ≤ 8*a*(a+b)*DS n (2*a^2) (2*b^2) := by positivity
    linarith only [h1,hSu0,hSv0,h2]
  unfold exteriorD
  have hh := mul_le_mul_of_nonneg_left hKA hbeta
  have hpow := pow_le_pow_left₀ hu huU (n-1)
  have hpos : 0 ≤ 4*a*(2*a^2)^(n-1) := by positivity
  linarith only [hK, hh, hpow, hpos]

theorem no_three_sign_changes_of_blocks (a : ℕ → ℝ) (L R : ℕ)
    (hfirst : ∀ i < L, 0 ≤ a i) (hmiddle : ∀ i, L ≤ i → i < R → a i ≤ 0)
    (hlast : ∀ i, R ≤ i → 0 ≤ a i) : ¬ MoreThanSignChanges a 2 := by
  rintro ⟨f, hf, hs⟩
  have hs0 : a (f 0) * a (f 1) < 0 := hs 0
  have hs1 : a (f 1) * a (f 2) < 0 := hs 1
  have hs2 : a (f 2) * a (f 3) < 0 := hs 2
  have hf0 : f 0 < f 1 := hf (by decide)
  have hf1 : f 1 < f 2 := hf (by decide)
  have hf2 : f 2 < f 3 := hf (by decide)
  have hneg {i : ℕ} (hi : a i < 0) : L ≤ i ∧ i < R := by
    exact ⟨not_lt.mp (fun h => hi.not_ge (hfirst i h)), not_le.mp (fun h => hi.not_ge (hlast i h))⟩
  have hbad {i j k : ℕ} (hij : i < j) (hjk : j < k)
      (hi : a i < 0) (hj : 0 < a j) (hk : a k < 0) : False := by
    exact hj.not_ge (hmiddle j ((hneg hi).1.trans hij.le) (hjk.trans (hneg hk).2))
  rcases mul_neg_iff.mp hs0 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have h2 : 0 < a (f 2) := pos_of_mul_neg_right hs1 h1.le
    have h3 : a (f 3) < 0 := neg_of_mul_neg_right hs2 h2.le
    exact hbad hf1 hf2 h1 h2 h3
  · have h2 : a (f 2) < 0 := neg_of_mul_neg_right hs1 h1.le
    exact hbad hf0 hf1 h0 h1 h2

theorem no_three_sign_changes_diagonal (a : ℕ → ℝ)
    (h0 : a 0 = 0) (hfirst : ∀ i, 1 ≤ i → i ≤ 5 → 0 < a i)
    (hmiddle : ∀ i, 6 ≤ i → i ≤ 9 → a i < 0)
    (hlast : ∀ i, 11 ≤ i → 0 < a i) : ¬ MoreThanSignChanges a 2 := by
  have hfirst' : ∀ i < 6, 0 ≤ a i := by
    intro i hi
    by_cases hz : i = 0
    · simp [hz,h0]
    · exact (hfirst i (by omega) (by omega)).le
  by_cases h10 : a 10 < 0
  · apply no_three_sign_changes_of_blocks a 6 11 hfirst'
    · intro i hi hj
      by_cases h : i = 10
      · simpa [h] using h10.le
      · exact (hmiddle i hi (by omega)).le
    · exact fun i h => (hlast i h).le
  · apply no_three_sign_changes_of_blocks a 6 10 hfirst'
    · exact fun i hi hj => (hmiddle i hi (by omega)).le
    · intro i hi
      by_cases h : i = 10
      · simpa [h] using not_lt.mp h10
      · exact (hlast i (by omega)).le

theorem localArcSigns_of_head_tail (p : Param) (l : ℝ) (N : ℕ)
    (_hN : 11 ≤ N) (hN' : N ≤ 48)
    (hk : 0 < deriv (fun x => kernel x p) l) (hb : 0 < boundaryBeta p l)
    (hfirst : ∀ n, 1 ≤ n → n ≤ 5 → 0 < coeff n p (boundaryBeta p l))
    (hmiddle : ∀ n, 6 ≤ n → n ≤ 9 → coeff n p (boundaryBeta p l) < 0)
    (hhead : ∀ n, 11 ≤ n → n < N → 0 < coeff n p (boundaryBeta p l))
    (htail : ∀ n, N ≤ n → 0 < coeff n p (boundaryBeta p l)) :
    LocalArcSigns p l := by
  refine ⟨hk,hb,hfirst 1 (by decide) (by decide),?_,fun n hn => htail n (hN'.trans hn)⟩
  apply no_three_sign_changes_diagonal
  · simp
  · intro i hi hj
    simpa only [ite_eq_right (show i ≠ 0 by omega), ite_eq_left (show i < 48 by omega)]
      using hfirst i hi hj
  · intro i hi hj
    simpa only [ite_eq_right (show i ≠ 0 by omega), ite_eq_left (show i < 48 by omega)]
      using hmiddle i hi hj
  · intro i hi
    have hi0 : i ≠ 0 := by omega
    by_cases h48 : i < 48
    · rw [ite_eq_right hi0, ite_eq_left h48]
      by_cases h : i < N
      · exact hhead i hi h
      · exact htail i (not_lt.mp h)
    · simp [hi0,h48]

/-! ## Adaptive infinite tails and continuous contraction families -/

noncomputable def tailValue (n : ℕ) (a b beta Z q r : ℝ) : ℝ :=
  4*b - 2*q^(n-1) - (2*a/Z)*((n:ℝ)-1)*q^(n-2) -
  4*(a+b)*(n:ℝ)*r^(n-1) - (beta*a/(2*Z^2))*((n:ℝ)-1)*((n:ℝ)-2)*q^(n-3)

theorem tailValue_mono {N n : ℕ} {a b beta Z q r : ℝ}
    (hN : 3 ≤ N) (hn : N ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hbe : 0 ≤ beta)
    (hZ : 0 < Z) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hqN : q*(N:ℝ) ≤ (N:ℝ)-2) (hrN : r*(N:ℝ) ≤ (N:ℝ)-2) :
    tailValue N a b beta Z q r ≤ tailValue n a b beta Z q r := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hq1 : q ≤ 1 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show (0:ℝ) < N by linarith)]
  have hr1 : r ≤ 1 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show (0:ℝ) < N by linarith)]
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    apply ih.trans
    have hn' : 3 ≤ n := hN.trans hn
    have hNn : (N:ℝ) ≤ n := by exact_mod_cast hn
    have hqn : q*(n:ℝ) ≤ (n:ℝ)-2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hNn)]
    have hrn : r*(n:ℝ) ≤ (n:ℝ)-2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hNn)]
    have h1 : q^(n+1-1) ≤ q^(n-1) := by
      rw [show n+1-1=(n-1)+1 by omega,pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hq _) hq1
    have h2 : (((n+1:ℕ):ℝ)-1)*q^(n+1-2) ≤ ((n:ℝ)-1)*q^(n-2) := by
      rw [show n+1-2=(n-2)+1 by omega,pow_succ,Nat.cast_add,Nat.cast_one]
      calc
        _ = (q*(n:ℝ))*q^(n-2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq _)
    have h3 : ((n+1:ℕ):ℝ)*r^(n+1-1) ≤ (n:ℝ)*r^(n-1) := by
      rw [show n+1-1=(n-1)+1 by omega,pow_succ,Nat.cast_add,Nat.cast_one]
      calc
        _ = (r*(n+1:ℝ))*r^(n-1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr _)
    have h4 : (((n+1:ℕ):ℝ)-1)*(((n+1:ℕ):ℝ)-2)*q^(n+1-3) ≤
        ((n:ℝ)-1)*((n:ℝ)-2)*q^(n-3) := by
      rw [show n+1-3=(n-3)+1 by omega,pow_succ,Nat.cast_add,Nat.cast_one]
      have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn'
      calc
        _ = ((((n:ℝ)-1)*q^(n-3)) * (q*(n:ℝ))) := by ring
        _ ≤ (((n:ℝ)-1)*q^(n-3)) * ((n:ℝ)-2) :=
          mul_le_mul_of_nonneg_left hqn (mul_nonneg (by linarith) (pow_nonneg hq _))
        _ = _ := by ring
    have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*a/Z by positivity)
    have h3' := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4*(a+b) by positivity)
    have h4' := mul_le_mul_of_nonneg_left h4 (show 0 ≤ beta*a/(2*Z^2) by positivity)
    unfold tailValue
    linarith only [h1,h2',h3',h4']

theorem exterior_deriv_positive_of_tail {N n : ℕ} {a b beta : ℝ}
    (hN : 3 ≤ N) (hn : N ≤ n) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2)
    (hbe : 0 ≤ beta)
    (hqN : ((1-a)/(1+a*b))*(N:ℝ) ≤ (N:ℝ)-2)
    (hrN : ((2*b^2)/(1+a*b))*(N:ℝ) ≤ (N:ℝ)-2)
    (hpos : 0 < tailValue N a b beta (1+a*b) ((1-a)/(1+a*b)) ((2*b^2)/(1+a*b))) :
    0 < deriv (fun x => coeff n (x,b) (beta-2*(x-a))) a := by
  let Z := 1+a*b
  have hb0 : 0 ≤ b := ha.trans hab
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have ha1 : 0 ≤ 1-a := by linarith
  have ht := hpos.trans_le (tailValue_mono hN hn ha hb0 hbe hZ
    (div_nonneg ha1 hZ.le) (div_nonneg (by positivity) hZ.le) hqN hrN)
  have hD := exteriorD_lower (hN.trans hn) ha hab hb hbe (le_refl (1-a))
    (show 1-b ≤ 1-a by linarith) (show 2*a^2 ≤ 2*b^2 by gcongr) le_rfl
  have hp1 : Z^(n-1) = Z^(n-2)*Z := by
    rw [← pow_succ, show n-2+1=n-1 by omega]
  have hp2 : Z^(n-1) = Z^(n-3)*Z^2 := by
    rw [← pow_add, show n-3+2=n-1 by omega]
  have c1 (x : ℝ) : (x/Z)^(n-1)*Z^(n-1) = x^(n-1) := by
    rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hZ.ne')]
  have c2 (x : ℝ) : (x/Z)^(n-2) / Z * Z^(n-1) = x^(n-2) := by
    rw [hp1, div_pow]
    field_simp
  have c3 (x : ℝ) : (x/Z)^(n-3) / Z^2 * Z^(n-1) = x^(n-3) := by
    rw [hp2, div_pow]
    field_simp
  have hs :
      tailValue n a b beta Z ((1-a)/Z) ((2*b^2)/Z) * Z^(n-1) ≤ exteriorD n a b beta := by
    unfold tailValue
    convert hD using 1
    calc
      _ = 4*b*Z^(n-1) - 2*(((1-a)/Z)^(n-1)*Z^(n-1)) -
          (2*a*((n:ℝ)-1))*(((1-a)/Z)^(n-2)/Z*Z^(n-1)) -
          4*(a+b)*(n:ℝ)*(((2*b^2)/Z)^(n-1)*Z^(n-1)) -
          (beta*a*((n:ℝ)-1)*((n:ℝ)-2)/2)*(((1-a)/Z)^(n-3)/Z^2*Z^(n-1)) := by ring
      _ = _ := by rw [c1,c1,c2,c3]
  rw [(exterior_hasDerivAt n a b beta).deriv]
  exact mul_pos (Nat.cast_pos.mpr (by omega)) ((mul_pos ht (pow_pos hZ _)).trans_le hs)




theorem contract_family {E : Type*} [MetricSpace E] [CompleteSpace E]
    (S : Set E) (hS : IsClosed S) (hne : S.Nonempty)
    (W : Set ℝ) (T : ℝ → E → E) (q : NNReal) (hq : q < 1) (C : ℝ) (hC : 0 ≤ C)
    (hmap : ∀ w ∈ W, MapsTo (T w) S S)
    (hcontract : ∀ w ∈ W, ∀ x ∈ S, ∀ y ∈ S, dist (T w x) (T w y) ≤ (q : ℝ) * dist x y)
    (hparam : ∀ w ∈ W, ∀ v ∈ W, ∀ z ∈ S, dist (T w z) (T v z) ≤ C * |w-v|) :
    ∃ r : ℝ → E, (∀ w ∈ W, r w ∈ S ∧ T w (r w) = r w ∧
      ∀ x ∈ S, T w x = x → x = r w) ∧
      (∀ w ∈ W, ∀ v ∈ W, dist (r w) (r v) ≤ C / (1 - (q : ℝ)) * |w-v|) ∧
      ContinuousOn r W := by
  classical
  have : IsClosed S := hS
  have : Nonempty S := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let U (w : ℝ) (hw : w ∈ W) (x : S) : S := ⟨T w x, hmap w hw x.property⟩
  have hc (w : ℝ) (hw : w ∈ W) : ContractingWith q (U w hw) :=
    ⟨hq, LipschitzWith.of_dist_le_mul fun x y => hcontract w hw x x.property y y.property⟩
  let p (w : ℝ) (hw : w ∈ W) : S := (hc w hw).fixedPoint (U w hw)
  have hp (w : ℝ) (hw : w ∈ W) : Function.IsFixedPt (U w hw) (p w hw) :=
    (hc w hw).fixedPoint_isFixedPt
  let r (w : ℝ) : E := if hw : w ∈ W then p w hw else hne.choose
  have hr (w : ℝ) (hw : w ∈ W) : r w = p w hw := dite_eq_left hw
  have hqR : (q : ℝ) < 1 := by exact_mod_cast hq
  have hbound (w : ℝ) (hw : w ∈ W) (v : ℝ) (hv : v ∈ W) :
      dist (r w) (r v) ≤ C / (1 - (q : ℝ)) * |w-v| := by
    rw [hr w hw, hr v hv]
    have hh := (hc w hw).dist_fixedPoint_fixedPoint_of_dist_le' (U v hv) (hp w hw)
      (hp v hv) (fun z : S => hparam w hw v hv z z.property)
    rw [mul_div_right_comm] at hh
    exact hh
  refine ⟨r, ?_, hbound, ?_⟩
  · intro w hw
    rw [hr w hw]
    refine ⟨(p w hw).property, congrArg Subtype.val (hp w hw).eq, ?_⟩
    intro x hx htx
    have hfix : Function.IsFixedPt (U w hw) (⟨x,hx⟩ : S) := Subtype.ext htx
    exact congrArg Subtype.val ((hc w hw).fixedPoint_unique hfix)
  · rw [continuousOn_iff_continuous_domRestrict]
    let M : NNReal := ⟨C / (1 - (q : ℝ)), div_nonneg hC (sub_nonneg.mpr hqR.le)⟩
    apply LipschitzWith.continuous (K := M)
    apply LipschitzWith.of_dist_le_mul
    intro w v
    change dist (r w) (r v) ≤ (C / (1 - (q : ℝ))) * dist (w : ℝ) v
    rw [Real.dist_eq]
    exact hbound w w.property v v.property

theorem mvt_slope_mem {a b x y : ℝ} {f df : ℝ → ℝ} {S : Set ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ z ∈ Ioo a b, HasDerivAt f (df z) z)
    (he : ∀ z ∈ Icc a b, df z ∈ S) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ∃ d ∈ S, f y - f x = d * (y - x) := by
  wlog hxy : x ≤ y generalizing x y
  · obtain ⟨d, hds, h⟩ := this hy hx (le_of_not_ge hxy)
    exact ⟨d,hds,by linarith only [h]⟩
  rcases eq_or_lt_of_le hxy with h | h
  · subst y
    exact ⟨df x, he x hx, by simp⟩
  · have hsubset : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hsub' : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
    obtain ⟨z,hz,hdz⟩ := exists_hasDerivAt_eq_slope f df h (hf.mono hsubset)
      (fun t ht => hd t (hsub' ht))
    exact ⟨df z,he z (hsubset (Ioo_subset_Icc_self hz)),
      ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp hdz).symm⟩

theorem root_pair_monotone
    {a b c d wLo wHi : ℝ} (hlo : 0 ≤ wLo)
    (F G Fm Fl Fw Gm Gl Gw : ℝ → ℝ → ℝ → ℝ)
    (Sm Sl Sw Tm Tl Tw : Set ℝ)
    (hFm : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => F x l w) (Fm m l w) m)
    (hFl : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => F m x w) (Fl m l w) l)
    (hGm : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => G x l w) (Gm m l w) m)
    (hGl : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => G m x w) (Gl m l w) l)
    (hcF : ∀ m l, ContinuousOn (F m l) (Icc wLo wHi))
    (hcG : ∀ m l, ContinuousOn (G m l) (Icc wLo wHi))
    (hFw : ∀ m l w, 0 < w → HasDerivAt (F m l) (Fw m l w) w)
    (hGw : ∀ m l w, 0 < w → HasDerivAt (G m l) (Gw m l w) w)
    (encl : ∀ m ∈ Icc a b, ∀ l ∈ Icc c d, ∀ w ∈ Icc wLo wHi,
      Fm m l w ∈ Sm ∧ Fl m l w ∈ Sl ∧ Fw m l w ∈ Sw ∧
      Gm m l w ∈ Tm ∧ Gl m l w ∈ Tl ∧ Gw m l w ∈ Tw)
    (sgns : ∀ A ∈ Sm, ∀ B ∈ Sl, ∀ C ∈ Sw, ∀ D ∈ Tm, ∀ E ∈ Tl, ∀ H ∈ Tw,
      A*E-B*D < 0 ∧ B*H-E*C < 0 ∧ D*C-A*H < 0)
    {m₁ l₁ w₁ m₂ l₂ w₂ : ℝ}
    (hm₁ : m₁ ∈ Icc a b) (hl₁ : l₁ ∈ Icc c d) (hw₁ : w₁ ∈ Icc wLo wHi)
    (hm₂ : m₂ ∈ Icc a b) (hl₂ : l₂ ∈ Icc c d) (hw₂ : w₂ ∈ Icc wLo wHi)
    (hw : w₁ < w₂) (hf₁ : F m₁ l₁ w₁ = 0) (hg₁ : G m₁ l₁ w₁ = 0)
    (hf₂ : F m₂ l₂ w₂ = 0) (hg₂ : G m₂ l₂ w₂ = 0) : m₁ < m₂ ∧ l₁ < l₂ := by
  have wp : 0 ≤ w₁ := hlo.trans hw₁.1
  obtain ⟨A,hA,eA⟩ := mvt_slope_mem
    (fun x _ => (hFm x l₁ w₁ wp).continuousAt.continuousWithinAt)
    (fun x _ => hFm x l₁ w₁ wp)
    (fun x hx => (encl x hx l₁ hl₁ w₁ hw₁).1) hm₁ hm₂
  obtain ⟨B,hB,eB⟩ := mvt_slope_mem
    (fun x _ => (hFl m₂ x w₁ wp).continuousAt.continuousWithinAt)
    (fun x _ => hFl m₂ x w₁ wp)
    (fun x hx => (encl m₂ hm₂ x hx w₁ hw₁).2.1) hl₁ hl₂
  obtain ⟨C,hC,eC⟩ := mvt_slope_mem (hcF m₂ l₂)
    (fun x hx => hFw m₂ l₂ x (hlo.trans_lt hx.1))
    (fun x hx => (encl m₂ hm₂ l₂ hl₂ x hx).2.2.1) hw₁ hw₂
  obtain ⟨D,hD,eD⟩ := mvt_slope_mem
    (fun x _ => (hGm x l₁ w₁ wp).continuousAt.continuousWithinAt)
    (fun x _ => hGm x l₁ w₁ wp)
    (fun x hx => (encl x hx l₁ hl₁ w₁ hw₁).2.2.2.1) hm₁ hm₂
  obtain ⟨E,hE,eE⟩ := mvt_slope_mem
    (fun x _ => (hGl m₂ x w₁ wp).continuousAt.continuousWithinAt)
    (fun x _ => hGl m₂ x w₁ wp)
    (fun x hx => (encl m₂ hm₂ x hx w₁ hw₁).2.2.2.2.1) hl₁ hl₂
  obtain ⟨H,hH,eH⟩ := mvt_slope_mem (hcG m₂ l₂)
    (fun x hx => hGw m₂ l₂ x (hlo.trans_lt hx.1))
    (fun x hx => (encl m₂ hm₂ l₂ hl₂ x hx).2.2.2.2.2) hw₁ hw₂
  have eF : A*(m₂-m₁)+B*(l₂-l₁)+C*(w₂-w₁) = 0 := by
    linarith only [eA,eB,eC,hf₁,hf₂]
  have eG : D*(m₂-m₁)+E*(l₂-l₁)+H*(w₂-w₁) = 0 := by
    linarith only [eD,eE,eH,hg₁,hg₂]
  have em : (A*E-B*D)*(m₂-m₁) = (B*H-E*C)*(w₂-w₁) := by
    linear_combination E*eF - B*eG
  have el : (A*E-B*D)*(l₂-l₁) = (D*C-A*H)*(w₂-w₁) := by
    linear_combination A*eG - D*eF
  obtain ⟨det, sm, sl⟩ := sgns A hA B hB C hC D hD E hE H hH
  have pm : (A*E-B*D)*(m₂-m₁) < 0 := em ▸ mul_neg_of_neg_of_pos sm (sub_pos.mpr hw)
  have pl : (A*E-B*D)*(l₂-l₁) < 0 := el ▸ mul_neg_of_neg_of_pos sl (sub_pos.mpr hw)
  exact ⟨sub_pos.mp (pos_of_mul_neg_right pm det.le),sub_pos.mp (pos_of_mul_neg_right pl det.le)⟩


private theorem chart_abs_mvt {a b x y C : ℝ} {f df : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ z ∈ Ioo a b, HasDerivAt f (df z) z)
    (he : ∀ z ∈ Icc a b, |df z| ≤ C) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ C * |x - y| := by
  obtain ⟨d, hd, eq⟩ := mvt_slope_mem hf hd
    (S := {d | |d| ≤ C}) he hy hx
  rw [eq, abs_mul]
  exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)

noncomputable def chartT (F G : ℝ → ℝ → ℝ → ℝ) (b00 b01 b10 b11 cm cl rm rl w : ℝ)
    (z : ℝ × ℝ) : ℝ × ℝ :=
  let m := cm + rm * z.1
  let l := cl + rl * z.2
  (z.1 - (b00 * F m l w + b01 * G m l w) / rm,
    z.2 - (b10 * F m l w + b11 * G m l w) / rl)

set_option maxHeartbeats 1500000 in
theorem rectangle_chart
    (F G Fm Fl Fw Gm Gl Gw : ℝ → ℝ → ℝ → ℝ)
    (b00 b01 b10 b11 cm cl rm rl wa wb wc A00 A01 A10 A11 P0 P1 : ℝ)
    (q : NNReal) (hq : q < 1)
    (hrm : 0 < rm) (hrl : 0 < rl) (hdet : b00*b11-b01*b10 ≠ 0)
    (hwa : 0 ≤ wa) (hwc : wc ∈ Icc wa wb)
    (hP0 : 0 ≤ P0) (hP1 : 0 ≤ P1)
    (hrow0 : A00 + A01 ≤ (q : ℝ)) (hrow1 : A10 + A11 ≤ (q : ℝ))
    (hA00 : 0 ≤ A00) (hA01 : 0 ≤ A01) (hA10 : 0 ≤ A10) (hA11 : 0 ≤ A11)
    (hc0 : |(b00 * F cm cl wc+b01 * G cm cl wc)/rm| +
      P0 * max |wa-wc| |wb-wc| ≤ 1-(q:ℝ))
    (hc1 : |(b10 * F cm cl wc+b11 * G cm cl wc)/rl| +
      P1 * max |wa-wc| |wb-wc| ≤ 1-(q:ℝ))
    (hFm : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => F x l w) (Fm m l w) m)
    (hFl : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => F m x w) (Fl m l w) l)
    (hGm : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => G x l w) (Gm m l w) m)
    (hGl : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => G m x w) (Gl m l w) l)
    (hcF : ∀ m l, ContinuousOn (F m l) (Icc wa wb))
    (hcG : ∀ m l, ContinuousOn (G m l) (Icc wa wb))
    (hFw : ∀ m l w, 0 < w → HasDerivAt (F m l) (Fw m l w) w)
    (hGw : ∀ m l w, 0 < w → HasDerivAt (G m l) (Gw m l w) w)
    (hb : ∀ m ∈ Icc (cm-rm) (cm+rm), ∀ l ∈ Icc (cl-rl) (cl+rl),
      ∀ w ∈ Icc wa wb,
      |1-(b00*Fm m l w+b01*Gm m l w)| ≤ A00 ∧
      |(b00*Fl m l w+b01*Gl m l w)*rl/rm| ≤ A01 ∧
      |(b10*Fm m l w+b11*Gm m l w)*rm/rl| ≤ A10 ∧
      |1-(b10*Fl m l w+b11*Gl m l w)| ≤ A11 ∧
      |(b00*Fw m l w+b01*Gw m l w)/rm| ≤ P0 ∧
      |(b10*Fw m l w+b11*Gw m l w)/rl| ≤ P1) :
    ∃ m l : ℝ → ℝ, ContinuousOn m (Icc wa wb) ∧ ContinuousOn l (Icc wa wb) ∧
      ∀ w ∈ Icc wa wb, m w ∈ Icc (cm-rm) (cm+rm) ∧ l w ∈ Icc (cl-rl) (cl+rl) ∧
        F (m w) (l w) w = 0 ∧ G (m w) (l w) w = 0 ∧
        |m w - cm| ≤ rm * (|(b00 * F cm cl wc+b01 * G cm cl wc)/rm| +
          P0 * max |wa-wc| |wb-wc| + A00 + A01) ∧
        |l w - cl| ≤ rl * (|(b10 * F cm cl wc+b11 * G cm cl wc)/rl| +
          P1 * max |wa-wc| |wb-wc| + A10 + A11) ∧
        ∀ m' ∈ Icc (cm-rm) (cm+rm), ∀ l' ∈ Icc (cl-rl) (cl+rl),
          F m' l' w = 0 → G m' l' w = 0 → m' = m w ∧ l' = l w := by
  let S : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
  let T := chartT F G b00 b01 b10 b11 cm cl rm rl
  let W := Icc wa wb
  let o : ℝ × ℝ := (0,0)
  have oS : o ∈ S := by norm_num [o, S]
  have mx {x : ℝ} (hx : x ∈ Icc (-1) 1) : cm + rm*x ∈ Icc (cm-rm) (cm+rm) := by
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have lx {x : ℝ} (hx : x ∈ Icc (-1) 1) : cl + rl*x ∈ Icc (cl-rl) (cl+rl) := by
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have dists (x y : ℝ × ℝ) : dist x y = max |x.1-y.1| |x.2-y.2| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have splits (w) (hw : w ∈ W) (x y : ℝ × ℝ) (hx : x ∈ S) (hy : y ∈ S) :
      |(T w x).1 - (T w y).1| ≤ A00*|x.1-y.1| + A01*|x.2-y.2| ∧
      |(T w x).2 - (T w y).2| ≤ A10*|x.1-y.1| + A11*|x.2-y.2| := by
    have hw0 := hwa.trans hw.1
    let z : ℝ × ℝ := (y.1, x.2)
    have dm (u : ℝ) : HasDerivAt (fun t : ℝ => cm+rm*t) rm u := by
      simpa using ((hasDerivAt_id' u).const_mul rm).const_add cm
    have dl (u : ℝ) : HasDerivAt (fun t : ℝ => cl+rl*t) rl u := by
      simpa using ((hasDerivAt_id' u).const_mul rl).const_add cl
    have D00 u : HasDerivAt (fun t => (T w (t,x.2)).1)
        (1-(b00*Fm (cm+rm*u) (cl+rl*x.2) w+b01*Gm (cm+rm*u) (cl+rl*x.2) w)) u := by
      convert (hasDerivAt_id' u).sub ((((hFm (cm+rm*u) (cl+rl*x.2) w hw0).comp u (dm u)).const_mul b00 |>.add
        (((hGm (cm+rm*u) (cl+rl*x.2) w hw0).comp u (dm u)).const_mul b01)).div_const rm) using 1
      · rfl
      · field_simp [hrm.ne', hrl.ne']
    have D01 u : HasDerivAt (fun t => (T w (y.1,t)).1)
        (-(b00*Fl (cm+rm*y.1) (cl+rl*u) w+b01*Gl (cm+rm*y.1) (cl+rl*u) w)*rl/rm) u := by
      convert (hasDerivAt_const u y.1).sub ((((hFl (cm+rm*y.1) (cl+rl*u) w hw0).comp u (dl u)).const_mul b00 |>.add
        (((hGl (cm+rm*y.1) (cl+rl*u) w hw0).comp u (dl u)).const_mul b01)).div_const rm) using 1
      · rfl
      · ring
    have D10 u : HasDerivAt (fun t => (T w (t,x.2)).2)
        (-(b10*Fm (cm+rm*u) (cl+rl*x.2) w+b11*Gm (cm+rm*u) (cl+rl*x.2) w)*rm/rl) u := by
      convert (hasDerivAt_const u x.2).sub ((((hFm (cm+rm*u) (cl+rl*x.2) w hw0).comp u (dm u)).const_mul b10 |>.add
        (((hGm (cm+rm*u) (cl+rl*x.2) w hw0).comp u (dm u)).const_mul b11)).div_const rl) using 1
      · rfl
      · ring
    have D11 u : HasDerivAt (fun t => (T w (y.1,t)).2)
        (1-(b10*Fl (cm+rm*y.1) (cl+rl*u) w+b11*Gl (cm+rm*y.1) (cl+rl*u) w)) u := by
      convert (hasDerivAt_id' u).sub ((((hFl (cm+rm*y.1) (cl+rl*u) w hw0).comp u (dl u)).const_mul b10 |>.add
        (((hGl (cm+rm*y.1) (cl+rl*u) w hw0).comp u (dl u)).const_mul b11)).div_const rl) using 1
      · rfl
      · field_simp [hrm.ne', hrl.ne']
    have e00 : |(T w x).1-(T w z).1| ≤ A00*|x.1-y.1| :=
      chart_abs_mvt (fun u _ => (D00 u).continuousAt.continuousWithinAt) (fun u _ => D00 u)
        (fun u hu => (hb _ (mx hu) _ (lx hx.2) _ hw).1) hx.1 hy.1
    have e01 : |(T w z).1-(T w y).1| ≤ A01*|x.2-y.2| :=
      chart_abs_mvt (fun u _ => (D01 u).continuousAt.continuousWithinAt) (fun u _ => D01 u)
        (fun u hu => by simpa only [neg_mul, neg_div, abs_neg] using (hb _ (mx hy.1) _ (lx hu) _ hw).2.1) hx.2 hy.2
    have e10 : |(T w x).2-(T w z).2| ≤ A10*|x.1-y.1| :=
      chart_abs_mvt (fun u _ => (D10 u).continuousAt.continuousWithinAt) (fun u _ => D10 u)
        (fun u hu => by simpa only [neg_mul, neg_div, abs_neg] using (hb _ (mx hu) _ (lx hx.2) _ hw).2.2.1) hx.1 hy.1
    have e11 : |(T w z).2-(T w y).2| ≤ A11*|x.2-y.2| :=
      chart_abs_mvt (fun u _ => (D11 u).continuousAt.continuousWithinAt) (fun u _ => D11 u)
        (fun u hu => (hb _ (mx hy.1) _ (lx hu) _ hw).2.2.2.1) hx.2 hy.2
    exact ⟨(abs_sub_le _ _ _).trans (add_le_add e00 e01), (abs_sub_le _ _ _).trans (add_le_add e10 e11)⟩
  have con w (hw : w ∈ W) x (hx : x ∈ S) y (hy : y ∈ S) :
      dist (T w x) (T w y) ≤ (q : ℝ)*dist x y := by
    obtain ⟨h0,h1⟩ := splits w hw x y hx hy
    rw [dists, dists]
    have aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ (q:ℝ)) :
        a*|x.1-y.1|+b*|x.2-y.2| ≤ (q:ℝ)*max |x.1-y.1| |x.2-y.2| := calc
      _ ≤ a*max |x.1-y.1| |x.2-y.2| + b*max |x.1-y.1| |x.2-y.2| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = (a+b)*max |x.1-y.1| |x.2-y.2| := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hab (le_trans (abs_nonneg _) (le_max_left _ _))
    exact max_le (h0.trans (aux _ _ hA00 hA01 hrow0)) (h1.trans (aux _ _ hA10 hA11 hrow1))
  have pars w (hw : w ∈ W) v (hv : v ∈ W) z (hz : z ∈ S) :
      |(T w z).1-(T v z).1| ≤ P0*|w-v| ∧ |(T w z).2-(T v z).2| ≤ P1*|w-v| := by
    let m := cm+rm*z.1
    let l := cl+rl*z.2
    have der0 u (hu : 0 < u) : HasDerivAt (fun t => (T t z).1)
        (-((b00*Fw m l u+b01*Gw m l u)/rm)) u := by
      convert (hasDerivAt_const u z.1).sub
        ((((hFw m l u hu).const_mul b00).add ((hGw m l u hu).const_mul b01)).div_const rm) using 1
      · rfl
      · ring
    have der1 u (hu : 0 < u) : HasDerivAt (fun t => (T t z).2)
        (-((b10*Fw m l u+b11*Gw m l u)/rl)) u := by
      convert (hasDerivAt_const u z.2).sub
        ((((hFw m l u hu).const_mul b10).add ((hGw m l u hu).const_mul b11)).div_const rl) using 1
      · rfl
      · ring
    constructor
    · apply chart_abs_mvt (df := fun u => -((b00*Fw m l u+b01*Gw m l u)/rm)) _ _ _ hw hv
      · exact continuousOn_const.sub ((((hcF m l).const_mul b00).add ((hcG m l).const_mul b01)).div_const rm)
      · intro u hu; exact der0 u (hwa.trans_lt hu.1)
      · intro u hu; rw [abs_neg]; exact (hb m (mx hz.1) l (lx hz.2) u hu).2.2.2.2.1
    · apply chart_abs_mvt (df := fun u => -((b10*Fw m l u+b11*Gw m l u)/rl)) _ _ _ hw hv
      · exact continuousOn_const.sub ((((hcF m l).const_mul b10).add ((hcG m l).const_mul b11)).div_const rl)
      · intro u hu; exact der1 u (hwa.trans_lt hu.1)
      · intro u hu; rw [abs_neg]; exact (hb m (mx hz.1) l (lx hz.2) u hu).2.2.2.2.2
  have cen w (hw : w ∈ W) :
      |(T w o).1| ≤ |(b00*F cm cl wc+b01*G cm cl wc)/rm| + P0*max |wa-wc| |wb-wc| ∧
      |(T w o).2| ≤ |(b10*F cm cl wc+b11*G cm cl wc)/rl| + P1*max |wa-wc| |wb-wc| := by
    have hdist : |w-wc| ≤ max |wa-wc| |wb-wc| := by
      rw [abs_le]
      exact ⟨by linarith [hw.1, neg_abs_le (wa-wc), le_max_left |wa-wc| |wb-wc|],
        by linarith [hw.2, le_abs_self (wb-wc), le_max_right |wa-wc| |wb-wc|]⟩
    obtain ⟨p0,p1⟩ := pars w hw wc hwc o oS
    constructor
    · have h : |(T wc o).1| = |(b00*F cm cl wc+b01*G cm cl wc)/rm| := by simp [T, chartT, o]
      have e := abs_sub_le (T w o).1 (T wc o).1 (0:ℝ)
      rw [sub_zero, sub_zero, h] at e
      linarith [mul_le_mul_of_nonneg_left hdist hP0]
    · have h : |(T wc o).2| = |(b10*F cm cl wc+b11*G cm cl wc)/rl| := by simp [T, chartT, o]
      have e := abs_sub_le (T w o).2 (T wc o).2 (0:ℝ)
      rw [sub_zero, sub_zero, h] at e
      linarith [mul_le_mul_of_nonneg_left hdist hP1]
  have cent w (hw : w ∈ W) : dist (T w o) o ≤ 1-(q:ℝ) := by
    rw [dists]
    simp only [o, sub_zero]
    exact max_le ((cen w hw).1.trans hc0) ((cen w hw).2.trans hc1)
  have maps w (hw : w ∈ W) : MapsTo (T w) S S := by
    intro z hz
    have hd : dist z o ≤ 1 := by
      rw [dists, max_le_iff]
      simp only [o, sub_zero]
      exact ⟨abs_le.mpr hz.1, abs_le.mpr hz.2⟩
    have he := dist_triangle (T w z) (T w o) o
    have hle : dist (T w z) o ≤ 1 := by
      have hdq : (q:ℝ)*dist z o ≤ (q:ℝ)*1 := mul_le_mul_of_nonneg_left hd q.property
      linarith only [he,con w hw z hz o oS,cent w hw,hdq]
    rw [dists, max_le_iff] at hle
    simp only [o, sub_zero] at hle
    exact ⟨abs_le.mp hle.1, abs_le.mp hle.2⟩
  have par w (hw : w ∈ W) v (hv : v ∈ W) z (hz : z ∈ S) :
      dist (T w z) (T v z) ≤ max P0 P1*|w-v| := by
    obtain ⟨p0,p1⟩ := pars w hw v hv z hz
    rw [dists]
    exact max_le (p0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
      (p1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
  obtain ⟨r, hr, _, hcont⟩ := contract_family S (isClosed_Icc.prod isClosed_Icc) ⟨o,oS⟩
    W T q hq (max P0 P1) (hP0.trans (le_max_left _ _)) maps con par
  refine ⟨fun w => cm+rm*(r w).1, fun w => cl+rl*(r w).2,
    continuousOn_const.add (hcont.fst.const_mul _), continuousOn_const.add (hcont.snd.const_mul _), ?_⟩
  intro w hw
  obtain ⟨hS, ht, hu⟩ := hr w hw
  let m := cm+rm*(r w).1
  let l := cl+rl*(r w).2
  have eq0 : b00*F m l w+b01*G m l w = 0 := by
    have he := congrArg Prod.fst ht
    change (r w).1-(b00*F m l w+b01*G m l w)/rm = (r w).1 at he
    exact (div_eq_zero_iff.mp (by linarith : (b00*F m l w+b01*G m l w)/rm = 0)).resolve_right hrm.ne'
  have eq1 : b10*F m l w+b11*G m l w = 0 := by
    have he := congrArg Prod.snd ht
    change (r w).2-(b10*F m l w+b11*G m l w)/rl = (r w).2 at he
    exact (div_eq_zero_iff.mp (by linarith : (b10*F m l w+b11*G m l w)/rl = 0)).resolve_right hrl.ne'
  have ef : (b00*b11-b01*b10)*F m l w = 0 := by linear_combination b11*eq0-b01*eq1
  have eg : (b00*b11-b01*b10)*G m l w = 0 := by linear_combination b00*eq1-b10*eq0
  have h0 : |(r w).1| ≤ |(b00*F cm cl wc+b01*G cm cl wc)/rm| +
      P0*max |wa-wc| |wb-wc| + A00 + A01 := by
    have hs := (splits w hw (r w) o hS oS).1
    rw [ht] at hs
    have hm := abs_sub_le (r w).1 (T w o).1 (0:ℝ)
    simp only [o, sub_zero] at hs
    simp only [sub_zero] at hm
    have hx := mul_le_mul_of_nonneg_left (abs_le.mpr hS.1) hA00
    have hy := mul_le_mul_of_nonneg_left (abs_le.mpr hS.2) hA01
    linarith only [hs,hm,hx,hy,(cen w hw).1]
  have h1 : |(r w).2| ≤ |(b10*F cm cl wc+b11*G cm cl wc)/rl| +
      P1*max |wa-wc| |wb-wc| + A10 + A11 := by
    have hs := (splits w hw (r w) o hS oS).2
    rw [ht] at hs
    have hm := abs_sub_le (r w).2 (T w o).2 (0:ℝ)
    simp only [o, sub_zero] at hs
    simp only [sub_zero] at hm
    have hx := mul_le_mul_of_nonneg_left (abs_le.mpr hS.1) hA10
    have hy := mul_le_mul_of_nonneg_left (abs_le.mpr hS.2) hA11
    linarith only [hs,hm,hx,hy,(cen w hw).2]
  refine ⟨mx hS.1, lx hS.2, (mul_eq_zero.mp ef).resolve_left hdet,
    (mul_eq_zero.mp eg).resolve_left hdet, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left, abs_mul, abs_of_pos hrm]
    exact mul_le_mul_of_nonneg_left h0 hrm.le
  · rw [add_sub_cancel_left, abs_mul, abs_of_pos hrl]
    exact mul_le_mul_of_nonneg_left h1 hrl.le
  intro m' hm' l' hl' hF hG
  let z : ℝ × ℝ := ((m'-cm)/rm, (l'-cl)/rl)
  have zm : cm+rm*z.1 = m' := by dsimp [z]; field_simp; ring
  have zl : cl+rl*z.2 = l' := by dsimp [z]; field_simp; ring
  have hz : z ∈ S :=
    ⟨⟨(le_div_iff₀ hrm).mpr (by linarith [hm'.1]), (div_le_iff₀ hrm).mpr (by linarith [hm'.2])⟩,
      ⟨(le_div_iff₀ hrl).mpr (by linarith [hl'.1]), (div_le_iff₀ hrl).mpr (by linarith [hl'.2])⟩⟩
  have hfix : T w z = z := by simp [T, chartT, zm, zl, hF, hG]
  have hzr := hu z hz hfix
  rw [hzr] at zm zl
  exact ⟨zm.symm,zl.symm⟩


theorem rectangle_unique {a b c d : ℝ}
    (F G Fm Fl Gm Gl : ℝ → ℝ → ℝ)
    (Sm Sl Tm Tl : Set ℝ)
    (hFm : ∀ m l, HasDerivAt (fun x => F x l) (Fm m l) m)
    (hFl : ∀ m l, HasDerivAt (F m) (Fl m l) l)
    (hGm : ∀ m l, HasDerivAt (fun x => G x l) (Gm m l) m)
    (hGl : ∀ m l, HasDerivAt (G m) (Gl m l) l)
    (encl : ∀ m ∈ Icc a b, ∀ l ∈ Icc c d,
      Fm m l ∈ Sm ∧ Fl m l ∈ Sl ∧ Gm m l ∈ Tm ∧ Gl m l ∈ Tl)
    (hn : ∀ A ∈ Sm, ∀ B ∈ Sl, ∀ D ∈ Tm, ∀ E ∈ Tl, A*E-B*D ≠ 0)
    {m₁ l₁ m₂ l₂ : ℝ}
    (hm₁ : m₁ ∈ Icc a b) (hl₁ : l₁ ∈ Icc c d)
    (hm₂ : m₂ ∈ Icc a b) (hl₂ : l₂ ∈ Icc c d)
    (hf₁ : F m₁ l₁ = 0) (hg₁ : G m₁ l₁ = 0)
    (hf₂ : F m₂ l₂ = 0) (hg₂ : G m₂ l₂ = 0) :
    m₁ = m₂ ∧ l₁ = l₂ := by
  obtain ⟨A,hA,eA⟩ := mvt_slope_mem
    (fun x _ => (hFm x l₁).continuousAt.continuousWithinAt) (fun x _ => hFm x l₁)
    (fun x hx => (encl x hx l₁ hl₁).1) hm₁ hm₂
  obtain ⟨B,hB,eB⟩ := mvt_slope_mem
    (fun x _ => (hFl m₂ x).continuousAt.continuousWithinAt) (fun x _ => hFl m₂ x)
    (fun x hx => (encl m₂ hm₂ x hx).2.1) hl₁ hl₂
  obtain ⟨D,hD,eD⟩ := mvt_slope_mem
    (fun x _ => (hGm x l₁).continuousAt.continuousWithinAt) (fun x _ => hGm x l₁)
    (fun x hx => (encl x hx l₁ hl₁).2.2.1) hm₁ hm₂
  obtain ⟨E,hE,eE⟩ := mvt_slope_mem
    (fun x _ => (hGl m₂ x).continuousAt.continuousWithinAt) (fun x _ => hGl m₂ x)
    (fun x hx => (encl m₂ hm₂ x hx).2.2.2) hl₁ hl₂
  have eF : A*(m₂-m₁)+B*(l₂-l₁) = 0 := by linarith only [eA,eB,hf₁,hf₂]
  have eG : D*(m₂-m₁)+E*(l₂-l₁) = 0 := by linarith only [eD,eE,hg₁,hg₂]
  have em : (A*E-B*D)*(m₂-m₁) = 0 := by linear_combination E*eF-B*eG
  have el : (A*E-B*D)*(l₂-l₁) = 0 := by linear_combination A*eG-D*eF
  have hd := hn A hA B hB D hD E hE
  exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp em).resolve_left hd)).symm,
    (sub_eq_zero.mp ((mul_eq_zero.mp el).resolve_left hd)).symm⟩


namespace Calibration
open Set FivePointMonotone.Solutions.Riesz.Certify

private def literal (q : ℚ) : J :=
  if q.den = 1 then J.lit q.num else ⟨[q.num * S / q.den], 1, true⟩

private theorem literal_sound (q : ℚ) : Encl 0 (literal q) (q : ℝ) := by
  unfold literal
  split_ifs with h
  · have hq : (q : ℝ) = (q.num : ℝ) := by rw [Rat.cast_def, h]; simp
    rw [hq]
    exact Encl.lit 0 q.num
  · intro _
    have hd : (0 : ℤ) < q.den := by exact_mod_cast q.pos
    have hdr : (0 : ℝ) < q.den := by exact_mod_cast q.pos
    let v : ℤ := q.num * S / q.den
    have hlo : (q.den : ℝ) * (v : ℝ) ≤ ((q.num * S : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_self_le (x := q.num * S) hd.ne')
    have hhi := roundUp (x := q.num * S) hd
    change ((q.num * S : ℤ) : ℝ) ≤ ((v : ℝ) + 1) * q.den at hhi
    have he : (S : ℝ) * (q : ℝ) = ((q.num * S : ℤ) : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def]
      push_cast
      ring
    simp only [value, zero_mul, add_zero, Int.cast_one]
    change |(S : ℝ) * (q : ℝ) - (v : ℝ)| ≤ 1
    rw [he, abs_le]
    have hl : (v : ℝ) ≤ ((q.num * S : ℤ) : ℝ) / (q.den : ℝ) :=
      (le_div_iff₀ hdr).mpr (by nlinarith only [hlo])
    have hu := (div_le_iff₀ hdr).mpr hhi
    constructor <;> linarith

private def box (lo hi : ℚ) : J :=
  (literal ((lo + hi) / 2)).grow (Int.ceil ((S : ℚ) * ((hi - lo) / 2))) true

private theorem box_sound (lo hi : ℚ) (x : ℝ) (hx : x ∈ Icc (lo : ℝ) (hi : ℝ)) :
    Encl 0 (box lo hi) x := by
  apply (literal_sound ((lo + hi) / 2)).grow
  intro _ _
  have hmid : |x - (((lo + hi) / 2 : ℚ) : ℝ)| ≤ (((hi - lo) / 2 : ℚ) : ℝ) := by
    push_cast
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hceil : (S : ℝ) * ((((hi - lo) / 2 : ℚ)) : ℝ) ≤
      (Int.ceil ((S : ℚ) * ((hi - lo) / 2)) : ℝ) := by
    exact_mod_cast (Int.le_ceil ((S : ℚ) * ((hi - lo) / 2)))
  rw [abs_mul, abs_of_pos spos]
  exact (mul_le_mul_of_nonneg_left hmid spos.le).trans hceil

/-! A small polynomial expression language keeps interval calculations and
mathematical formulas connected by a single structural soundness proof. -/

private inductive Expr where
  | const : ℚ → Expr
  | var : Fin 4 → Expr
  | add : Expr → Expr → Expr
  | neg : Expr → Expr
  | mul : Expr → Expr → Expr
  | pow : Expr → ℕ → Expr
  | div : Expr → Expr → Expr

private instance (n : ℕ) : OfNat Expr n := ⟨Expr.const n⟩
private instance : Add Expr := ⟨Expr.add⟩
private instance : Neg Expr := ⟨Expr.neg⟩
private instance : Sub Expr := ⟨fun x y => x + -y⟩
private instance : Mul Expr := ⟨Expr.mul⟩
private instance : Div Expr := ⟨Expr.div⟩
private instance : Pow Expr ℕ := ⟨Expr.pow⟩

private noncomputable def Expr.real (xs : Fin 4 → ℝ) : Expr → ℝ
  | .const q => q
  | .var i => xs i
  | .add e f => e.real xs + f.real xs
  | .neg e => -e.real xs
  | .mul e f => e.real xs * f.real xs
  | .pow e n => (e.real xs) ^ n
  | .div e f => e.real xs / f.real xs

@[simp] private theorem Expr.real_const (xs : Fin 4 → ℝ) (q : ℚ) :
    (Expr.const q).real xs = (q : ℝ) := rfl
@[simp] private theorem Expr.real_var (xs : Fin 4 → ℝ) (i : Fin 4) :
    (Expr.var i).real xs = xs i := rfl
@[simp] private theorem Expr.real_add (xs : Fin 4 → ℝ) (e f : Expr) :
    (e + f).real xs = e.real xs + f.real xs := rfl
@[simp] private theorem Expr.real_neg (xs : Fin 4 → ℝ) (e : Expr) :
    (-e).real xs = -e.real xs := rfl
@[simp] private theorem Expr.real_sub (xs : Fin 4 → ℝ) (e f : Expr) :
    (e - f).real xs = e.real xs - f.real xs := rfl
@[simp] private theorem Expr.real_mul (xs : Fin 4 → ℝ) (e f : Expr) :
    (e * f).real xs = e.real xs * f.real xs := rfl
@[simp] private theorem Expr.real_nat (xs : Fin 4 → ℝ) (n : ℕ) :
    (OfNat.ofNat n : Expr).real xs = (n : ℝ) := by
  change ((n : ℚ) : ℝ) = n
  simp

@[simp] private theorem Expr.real_0 (xs : Fin 4 → ℝ) :
    (0 : Expr).real xs = 0 := by
  change ((0 : ℚ) : ℝ) = 0
  norm_num
@[simp] private theorem Expr.real_1 (xs : Fin 4 → ℝ) :
    (1 : Expr).real xs = 1 := by
  change ((1 : ℚ) : ℝ) = 1
  norm_num
@[simp] private theorem Expr.real_2 (xs : Fin 4 → ℝ) :
    (2 : Expr).real xs = 2 := by
  change ((2 : ℚ) : ℝ) = 2
  norm_num
@[simp] private theorem Expr.real_3 (xs : Fin 4 → ℝ) :
    (3 : Expr).real xs = 3 := by
  change ((3 : ℚ) : ℝ) = 3
  norm_num
@[simp] private theorem Expr.real_4 (xs : Fin 4 → ℝ) :
    (4 : Expr).real xs = 4 := by
  change ((4 : ℚ) : ℝ) = 4
  norm_num
@[simp] private theorem Expr.real_6 (xs : Fin 4 → ℝ) :
    (6 : Expr).real xs = 6 := by
  change ((6 : ℚ) : ℝ) = 6
  norm_num


@[simp] private theorem Expr.real_8 (xs : Fin 4 → ℝ) :
    (8 : Expr).real xs = 8 := by
  change ((8 : ℚ) : ℝ) = 8
  norm_num
@[simp] private theorem Expr.real_32 (xs : Fin 4 → ℝ) :
    (32 : Expr).real xs = 32 := by
  change ((32 : ℚ) : ℝ) = 32
  norm_num
@[simp] private theorem Expr.real_40 (xs : Fin 4 → ℝ) :
    (40 : Expr).real xs = 40 := by
  change ((40 : ℚ) : ℝ) = 40
  norm_num

@[simp] private theorem Expr.real_pow (xs : Fin 4 → ℝ) (e : Expr) (n : ℕ) :
    (e ^ n).real xs = e.real xs ^ n := rfl

private def Expr.interval (xs : Fin 4 → J) : Expr → J
  | .const q => literal q
  | .var i => xs i
  | .add e f => e.interval xs + f.interval xs
  | .neg e => -e.interval xs
  | .mul e f => e.interval xs * f.interval xs
  | .pow e n => (e.interval xs).pow n
  | .div e f => e.interval xs / f.interval xs

private theorem Expr.sound (e : Expr) (xs : Fin 4 → ℝ) (bs : Fin 4 → J)
    (hxs : ∀ i, Encl 0 (bs i) (xs i)) : Encl 0 (e.interval bs) (e.real xs) := by
  have ht : |(0 : ℝ)| ≤ 1 := by norm_num
  induction e with
  | const q => exact literal_sound q
  | var i => exact hxs i
  | add e f he hf => exact he.add hf
  | neg e he => exact he.neg
  | mul e f he hf => exact he.mul hf ht
  | pow e n he => exact he.pow ht n
  | div e f he hf => exact he.div hf ht


private def Expr.sum (f : ℕ → Expr) : ℕ → Expr
  | 0 => 0
  | n + 1 => Expr.sum f n + f n

private theorem Expr.real_sum (xs : Fin 4 → ℝ) (f : ℕ → Expr) (n : ℕ) :
    (Expr.sum f n).real xs = ∑ j ∈ Finset.range n, (f j).real xs := by
  induction n with
  | zero => simp [Expr.sum]
  | succ n hn => simpa only [Expr.sum, Expr.real, Finset.sum_range_succ] using congrArg (fun t => t + (f n).real xs) hn

private def powerSumExpr (n : ℕ) (u v : Expr) : Expr :=
  Expr.sum (fun j => u ^ (n - 1 - j) * v ^ j) n

private theorem real_powerSumExpr (xs : Fin 4 → ℝ) (n : ℕ) (u v : Expr) :
    (powerSumExpr n u v).real xs = powerSum n (u.real xs) (v.real xs) := by
  unfold powerSumExpr powerSum
  rw [Expr.real_sum]
  apply Finset.sum_congr rfl
  intro j _
  rfl

private def Expr.addSmart (e f : Expr) : Expr :=
  match e, f with
  | .const q, .const r => .const (q + r)
  | .const q, f => if q = 0 then f else e + f
  | e, .const q => if q = 0 then e else e + f
  | e, f => e + f

private def Expr.mulSmart (e f : Expr) : Expr :=
  match e, f with
  | .const q, .const r => .const (q * r)
  | .const q, f => if q = 0 then 0 else if q = 1 then f else e * f
  | e, .const q => if q = 0 then 0 else if q = 1 then e else e * f
  | e, f => e * f

private def Expr.negSmart (e : Expr) : Expr :=
  match e with
  | .const q => .const (-q)
  | e => -e

private def Expr.powSmart (e : Expr) (n : ℕ) : Expr :=
  match e with
  | .const q => .const (q ^ n)
  | e => if n = 0 then 1 else if n = 1 then e else e ^ n

private theorem Expr.real_addSmart (xs : Fin 4 → ℝ) (e f : Expr) :
    (e.addSmart f).real xs = e.real xs + f.real xs := by
  cases e <;> cases f <;> simp [Expr.addSmart, Expr.real] <;> split_ifs <;> simp_all [Expr.real]

private theorem Expr.real_mulSmart (xs : Fin 4 → ℝ) (e f : Expr) :
    (e.mulSmart f).real xs = e.real xs * f.real xs := by
  cases e <;> cases f <;> simp [Expr.mulSmart, Expr.real] <;> split_ifs <;> simp_all [Expr.real]

private theorem Expr.real_negSmart (xs : Fin 4 → ℝ) (e : Expr) :
    e.negSmart.real xs = -e.real xs := by
  cases e <;> simp [Expr.negSmart, Expr.real]

private theorem Expr.real_powSmart (xs : Fin 4 → ℝ) (e : Expr) (n : ℕ) :
    (e.powSmart n).real xs = e.real xs ^ n := by
  cases e <;> simp [Expr.powSmart, Expr.real] <;> split_ifs <;> simp_all [Expr.real]

private def Expr.simplify : Expr → Expr
  | .const q => .const q
  | .var i => .var i
  | .add e f => e.simplify.addSmart f.simplify
  | .neg e => e.simplify.negSmart
  | .mul e f => e.simplify.mulSmart f.simplify
  | .pow e n => e.simplify.powSmart n
  | .div e f => .div e.simplify f.simplify

@[simp] private theorem Expr.real_simplify (xs : Fin 4 → ℝ) (e : Expr) :
    e.simplify.real xs = e.real xs := by
  induction e <;> simp_all [Expr.simplify, Expr.real, Expr.real_addSmart,
    Expr.real_mulSmart, Expr.real_negSmart, Expr.real_powSmart]


@[simp] private theorem Expr.real_div (xs : Fin 4 → ℝ) (e f : Expr) :
    (e/f).real xs = e.real xs / f.real xs := rfl

structure Box4 where
  lo : Fin 4 → ℚ
  hi : Fin 4 → ℚ

def Box4.Has (b : Box4) (xs : Fin 4 → ℝ) : Prop :=
  ∀ i, xs i ∈ Icc (b.lo i : ℝ) (b.hi i : ℝ)

private def Box4.boxes (b : Box4) : Fin 4 → J := fun i => box (b.lo i) (b.hi i)
private def check (e : Expr) (b : Box4) : Bool := (e.simplify.interval b.boxes).pos

private theorem check_sound (e : Expr) (b : Box4) {xs : Fin 4 → ℝ}
    (hx : b.Has xs) (h : check e b = true) : 0 < e.real xs := by
  have hh := e.simplify.sound xs b.boxes
    (fun i => box_sound (b.lo i) (b.hi i) (xs i) (hx i))
  exact e.real_simplify xs ▸ hh.positive (by norm_num) h

private def ea : Expr := .var 0
private def eb : Expr := .var 1
private def ea0 : Expr := .var 2
private def eβ : Expr := .var 3
private def eβeff : Expr := eβ - 2*(ea-ea0)
private def eZ : Expr := 1+ea*eb
private def eu : Expr := 1-ea
private def ev : Expr := 1-eb
private def eA : Expr := 2*ea^2
private def eB : Expr := 2*eb^2
private def nn (n : ℕ) : Expr := Expr.const n
@[simp] private theorem real_nn (xs : Fin 4 → ℝ) (n : ℕ) : (nn n).real xs = (n : ℝ) := by simp [nn]

private def shiftedExpr (n : ℕ) : Expr :=
  2*eu^n+2*ev^n+4*eZ^n+eA^n+eB^n-6-3*(Expr.const (1/2))^n

private def kExpr (n : ℕ) : Expr :=
  ea*powerSumExpr (n-1) eu ev-ev^(n-1)+2*(ea+eb)*powerSumExpr n eA eB

private def dsExpr (n : ℕ) (u v : Expr) : Expr :=
  Expr.sum (fun j => nn (n-1-j)*u^(n-2-j)*v^j) n

private theorem real_dsExpr (xs : Fin 4 → ℝ) (n : ℕ) (u v : Expr) :
    (dsExpr n u v).real xs = DS n (u.real xs) (v.real xs) := by
  unfold dsExpr DS
  rw [Expr.real_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp

private def kaExpr (n : ℕ) : Expr :=
  powerSumExpr (n-1) eu ev-ea*dsExpr (n-1) eu ev+
  2*powerSumExpr n eA eB+8*ea*(ea+eb)*dsExpr n eA eB

private def coeffExpr (n : ℕ) : Expr := shiftedExpr n + eβ * nn n * kExpr n

private def dExpr (n : ℕ) : Expr :=
  -2*eu^(n-1)+4*eb*eZ^(n-1)+4*ea*eA^(n-1)-2*kExpr n+eβeff*kaExpr n

private def eQ : Expr := eu/eZ
private def eR : Expr := eB/eZ

private def dTailExpr (n : ℕ) : Expr :=
  4*eb-2*eQ^(n-1)-(2*ea/eZ)*(nn n-1)*eQ^(n-2)-4*(ea+eb)*nn n*eR^(n-1)-
    (eβeff*ea/(2*eZ^2))*(nn n-1)*(nn n-2)*eQ^(n-3)

private def vals (a b a0 beta : ℝ) : Fin 4 → ℝ := ![a,b,a0,beta]

private theorem real_shiftedExpr (n : ℕ) (hn : n ≠ 0) (a b a0 beta : ℝ) :
    (shiftedExpr n).real (vals a b a0 beta) = shiftedMoment n (a,b) := by
  unfold shiftedExpr shiftedMoment momentAt familyEnergy Foundation.depthEnergy endpoint
  simp [vals,eu,ev,eZ,eA,eB,ea,eb,hn]
  ring_nf
  norm_num [one_div]

private theorem real_kExpr (n : ℕ) (a b a0 beta : ℝ) :
    (kExpr n).real (vals a b a0 beta) = momentKernel n (a,b) := by
  simp [kExpr, momentKernel, real_powerSumExpr, vals, eu,ev,eA,eB,ea,eb]

private theorem real_kaExpr (n : ℕ) (a b a0 beta : ℝ) :
    (kaExpr n).real (vals a b a0 beta) = kernelA n a b := by
  simp [kaExpr, kernelA, real_powerSumExpr, real_dsExpr, vals, eu,ev,eA,eB,ea,eb]

private theorem real_coeffExpr (n : ℕ) (hn : n ≠ 0) (a b a0 beta : ℝ) :
    (coeffExpr n).real (vals a b a0 beta) = coeff n (a,b) beta := by
  simp only [coeffExpr, Expr.real_add, Expr.real_mul, real_shiftedExpr n hn, real_kExpr, coeff]
  simp [vals,eβ]

private theorem real_dExpr (n : ℕ) (a b a0 beta : ℝ) :
    (dExpr n).real (vals a b a0 beta) = exteriorD n a b (beta-2*(a-a0)) := by
  simp only [dExpr, Expr.real_add, Expr.real_sub, Expr.real_mul, real_kExpr, real_kaExpr]
  simp [exteriorD,vals,ea,eb,ea0,eβ,eβeff,eZ,eu,eA]

private theorem real_dTailExpr (n : ℕ) (a b a0 beta : ℝ) :
    (dTailExpr n).real (vals a b a0 beta) =
      tailValue n a b (beta-2*(a-a0)) (1+a*b) ((1-a)/(1+a*b)) ((2*b^2)/(1+a*b)) := by
  simp [dTailExpr,tailValue,vals,ea,eb,ea0,eβ,eβeff,eZ,eu,eB,eQ,eR]

/-- Box variables are target depth a, deep depth b, root depth a₀, root beta. -/
def exteriorCheck (box : Box4) (N : ℕ) : Bool :=
  check eβeff box &&
  check (nn N-2-eQ*nn N) box &&
  check (nn N-2-eR*nn N) box &&
  check (dTailExpr N) box &&
  (List.range (N-2)).all (fun j => check (dExpr (j+2)) box)

private theorem root_beta_recenter (n : ℕ) (a b a0 beta : ℝ) :
    (fun x => coeff n (x,b) (beta-2*(x-a0))) =
      fun x => coeff n (x,b) ((beta-2*(a-a0))-2*(x-a)) := by
  funext x
  congr 1
  ring

theorem exteriorCheck_sound (box : Box4) (N : ℕ) (hN : 3 ≤ N) (a b a0 beta : ℝ)
    (hx : box.Has (vals a b a0 beta)) (h : exteriorCheck box N = true)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    0 < beta-2*(a-a0) ∧
      ∀ n, 2 ≤ n → 0 < deriv (fun x => coeff n (x,b) (beta-2*(x-a0))) a := by
  simp only [exteriorCheck,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hβ,hq⟩,hr⟩,ht⟩,hf⟩
  have hβ' := check_sound eβeff box hx hβ
  simp [eβeff,eβ,ea,ea0,vals] at hβ'
  refine ⟨sub_pos.mpr hβ',?_⟩
  intro n hn
  rw [root_beta_recenter n a b a0 beta]
  by_cases hnN : n < N
  · have hh := List.all_eq_true.mp hf (n-2) (List.mem_range.mpr (by omega))
    have he : n-2+2=n := by omega
    rw [he] at hh
    have hd := check_sound (dExpr n) box hx hh
    rw [real_dExpr] at hd
    rw [(exterior_hasDerivAt n a b (beta-2*(a-a0))).deriv]
    exact mul_pos (by exact_mod_cast (show 0<n by omega)) hd
  · have hq' := check_sound (nn N-2-eQ*nn N) box hx hq
    have hr' := check_sound (nn N-2-eR*nn N) box hx hr
    have ht' := check_sound (dTailExpr N) box hx ht
    simp [eQ,eR,ea,eb,eZ,eu,eB,vals] at hq' hr'
    rw [real_dTailExpr] at ht'
    exact exterior_deriv_positive_of_tail hN (not_lt.mp hnN) ha hab hb (sub_nonneg.mpr hβ'.le)
      (by linarith only [hq']) (by linarith only [hr']) ht'

/-- For a support box, only a (the root depth), b, and beta are read. -/
def supportCheck (box : Box4) (N : ℕ) : Bool :=
  check (nn N*ea-1) box &&
  check (4*eZ^N-6-3*(Expr.const (1/2))^N) box &&
  (List.range (N-1)).all (fun j =>
    let n := j+1
    if n = 10 then true else
    check (if 6 ≤ n ∧ n ≤ 9 then -(coeffExpr n) else coeffExpr n) box)

theorem supportCheck_sound (box : Box4) (N : ℕ) (hN : 11 ≤ N) (hN' : N ≤ 48)
    (a b a0 l : ℝ) (hx : box.Has (vals a b a0 (boundaryBeta (a,b) l)))
    (h : supportCheck box N = true)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2)
    (hk : 0 < deriv (fun x => kernel x (a,b)) l) (hβ : 0 < boundaryBeta (a,b) l) :
    LocalArcSigns (a,b) l := by
  simp only [supportCheck,Bool.and_eq_true] at h
  rcases h with ⟨⟨hA,hM⟩,hfinite⟩
  have hA' := check_sound (nn N*ea-1) box hx hA
  have hM' := check_sound (4*eZ^N-6-3*(Expr.const (1/2))^N) box hx hM
  simp [ea,eb,eZ,vals] at hA' hM'
  have hHead (n : ℕ) (hn : 1 ≤ n) (hlt : n < N) (h10 : n ≠ 10) :
      0 < (if 6 ≤ n ∧ n ≤ 9 then -(coeffExpr n) else coeffExpr n).real
        (vals a b a0 (boundaryBeta (a,b) l)) := by
    have hh := List.all_eq_true.mp hfinite (n-1) (List.mem_range.mpr (by omega))
    have he : n-1+1=n := by omega
    simp only [he, ite_eq_right h10] at hh
    exact check_sound _ _ hx hh
  refine localArcSigns_of_head_tail _ _ N hN hN' hk hβ ?_ ?_ ?_ ?_
  · intro n hn hn'
    have hh := hHead n hn (by omega) (by omega)
    simpa only [ite_eq_right (show ¬ (6 ≤ n ∧ n ≤ 9) by omega), real_coeffExpr n (by omega)] using hh
  · intro n hn hn'
    have hh := hHead n (by omega) (by omega) (by omega)
    simpa only [ite_eq_left (And.intro hn hn'), Expr.real_neg,
      real_coeffExpr n (by omega), neg_pos] using hh
  · intro n hn hlt
    have hh := hHead n (by omega) hlt (by omega)
    simpa only [ite_eq_right (show ¬ (6 ≤ n ∧ n ≤ 9) by omega), real_coeffExpr n (by omega)] using hh
  · intro n hn
    exact support_tail ha hab hb hβ.le (by omega) hn (by linarith only [hA'])
      (by rw [one_div, inv_pow]; linarith only [hM'])



structure ExteriorLeaf where
  lo : ℚ
  hi : ℚ
  cutoff : ℕ

structure Input where
  al : ℚ
  ah : ℚ
  bl : ℚ
  bh : ℚ
  ql : ℚ
  qh : ℚ
  cutoff : ℕ
  leaves : List ExteriorLeaf

def Input.supportBox (p : Input) : Box4 :=
  ⟨![p.al,p.bl,0,p.ql], ![p.ah,p.bh,0,p.qh]⟩

def Input.leafBox (p : Input) (leaf : ExteriorLeaf) : Box4 :=
  ⟨![leaf.lo,p.bl,p.al,p.ql], ![leaf.hi,p.bh,p.ah,p.qh]⟩

private def leafValid (p : Input) (leaf : ExteriorLeaf) : Bool :=
  decide (3 ≤ leaf.cutoff) && exteriorCheck (p.leafBox leaf) leaf.cutoff

private def coverFrom (p : Input) (lo hi : ℚ) : List ExteriorLeaf → Bool
  | [] => false
  | [leaf] => decide (lo = leaf.lo) && decide (leaf.hi = hi) &&
      decide (leaf.lo ≤ leaf.hi) && leafValid p leaf
  | leaf :: next :: rest => decide (lo = leaf.lo) && decide (leaf.lo ≤ leaf.hi) &&
      leafValid p leaf && coverFrom p leaf.hi hi (next :: rest)

private theorem coverFrom_sound (p : Input) (lo hi : ℚ) (ls : List ExteriorLeaf)
    (h : coverFrom p lo hi ls = true) (a : ℝ) (ha : a ∈ Icc (lo : ℝ) (hi : ℝ)) :
    ∃ leaf ∈ ls, a ∈ Icc (leaf.lo : ℝ) (leaf.hi : ℝ) ∧ leafValid p leaf = true := by
  induction ls generalizing lo with
  | nil => simp [coverFrom] at h
  | cons leaf rest ih =>
    cases rest with
    | nil =>
      simp only [coverFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hl,hh⟩,_⟩,hc⟩ := h
      exact ⟨leaf,by simp,by simpa only [← hl, hh] using ha,hc⟩
    | cons next tail =>
      simp only [coverFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hl,_⟩,hc⟩,ht⟩ := h
      by_cases ha' : a ≤ (leaf.hi : ℝ)
      · exact ⟨leaf,by simp,⟨by simpa only [hl] using ha.1,ha'⟩,hc⟩
      · obtain ⟨lf,hh,hr,hc'⟩ := ih leaf.hi ht ⟨(not_le.mp ha').le,ha.2⟩
        exact ⟨lf,List.mem_cons_of_mem leaf hh,hr,hc'⟩

def Input.check (p : Input) : Bool :=
  decide (0 < p.al) && decide (p.bh ≤ 1/2) && decide (0 < p.ql) &&
  decide (11 ≤ p.cutoff) && decide (p.cutoff ≤ 48) &&
  supportCheck p.supportBox p.cutoff &&
  coverFrom p p.al (143675/1000000) p.leaves

/-- Assemble both arc calibrations for a root and all exterior points. The
physical chart, not the interval box, supplies the ordering of a₀ and b. -/
theorem Input.sound (p : Input) (h : p.check = true) (a0 b l : ℝ)
    (ha0 : a0 ∈ Icc (p.al : ℝ) (p.ah : ℝ))
    (hb : b ∈ Icc (p.bl : ℝ) (p.bh : ℝ))
    (hβ : boundaryBeta (a0,b) l ∈ Icc (p.ql : ℝ) (p.qh : ℝ))
    (hab : a0 ≤ b) (hk : 0 < deriv (fun x => kernel x (a0,b)) l) :
    LocalArcSigns (a0,b) l ∧ ExteriorArcSigns (a0,b) l := by
  simp only [Input.check,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hal,hbh⟩,hql⟩,hN⟩,hN'⟩,hsupp⟩,hc⟩
  have hal' : (0 : ℝ) < (p.al : ℝ) := by exact_mod_cast hal
  have hql' : (0 : ℝ) < (p.ql : ℝ) := by exact_mod_cast hql
  have hbh' : (p.bh : ℝ) ≤ 1/2 := by
    have hh : (p.bh : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast hbh
    push_cast at hh
    exact hh
  let beta := boundaryBeta (a0,b) l
  constructor
  · have hbox : p.supportBox.Has (vals a0 b 0 beta) := by
      intro i
      fin_cases i
      · exact ha0
      · exact hb
      · exact ⟨le_rfl,le_rfl⟩
      · exact hβ
    exact supportCheck_sound p.supportBox p.cutoff hN hN' a0 b 0 l
      hbox hsupp (hal'.trans_le ha0.1) hab (hb.2.trans hbh') hk (hql'.trans_le hβ.1)
  · intro a hra hba hcap _hprod
    have ha : a ∈ Icc (p.al : ℝ) ((143675/1000000 : ℚ) : ℝ) :=
      ⟨ha0.1.trans hra, by push_cast; exact hcap⟩
    obtain ⟨leaf,_hleaf,hdepth,hvalid⟩ := coverFrom_sound p p.al (143675/1000000) p.leaves hc a ha
    simp only [leafValid,Bool.and_eq_true,decide_eq_true_eq] at hvalid
    have hbox : (p.leafBox leaf).Has (vals a b a0 beta) := by
      intro i
      fin_cases i
      · exact hdepth
      · exact hb
      · exact ha0
      · exact hβ
    obtain ⟨hBp,hderiv⟩ := exteriorCheck_sound _ _ hvalid.1 a b a0 beta hbox hvalid.2
      ((hal'.trans_le ha0.1).le.trans hra) hba (hb.2.trans hbh')
    exact ⟨fun n hn _ => hderiv n hn,fun hneg => False.elim (hBp.not_gt hneg)⟩


end Calibration

structure ChartInput where
  cm : ℚ
  cl : ℚ
  rm : ℚ
  rl : ℚ
  wa : ℚ
  wb : ℚ
  wc : ℚ
  b00 : ℚ
  b01 : ℚ
  b10 : ℚ
  b11 : ℚ
  deriving Repr

/-- All coordinates of the normalized Newton step are at most these upper bounds
in absolute value. Parameters 0–3 bound its Jacobian entries, 4–5 its parameter
derivatives, and 6–7 its centre residual. -/
def chartIntervals (lit : ℚ → J) (c : ChartInput) (V : Fin 8 → J) (Z : Fin 2 → J) : Fin 8 → J :=
  ![1-(lit c.b00*V 2+lit c.b01*V 5),
    (lit c.b00*V 3+lit c.b01*V 6)*lit c.rl/lit c.rm,
    (lit c.b10*V 2+lit c.b11*V 5)*lit c.rm/lit c.rl,
    1-(lit c.b10*V 3+lit c.b11*V 6),
    (lit c.b00*V 4+lit c.b01*V 7)/lit c.rm,
    (lit c.b10*V 4+lit c.b11*V 7)/lit c.rl,
    (lit c.b00*Z 0+lit c.b01*Z 1)/lit c.rm,
    (lit c.b10*Z 0+lit c.b11*Z 1)/lit c.rl]

def chartUp (a : J) : ℚ := (a.upper : ℚ) / S

def ChartInput.hw (c : ChartInput) : ℚ := max |c.wa-c.wc| |c.wb-c.wc|

def chartCheck (c : ChartInput) (D : Fin 8 → J) : Prop :=
  (∀ i, (D i).ok = true) ∧
  0 < c.rm ∧ 0 < c.rl ∧ 0 ≤ c.wa ∧ c.wa ≤ c.wc ∧ c.wc ≤ c.wb ∧
  c.b00*c.b11-c.b01*c.b10 ≠ 0 ∧
  (∀ i, 0 ≤ chartUp (D i)) ∧
  chartUp (D 0)+chartUp (D 1) ≤ 1/16 ∧
  chartUp (D 2)+chartUp (D 3) ≤ 1/16 ∧
  chartUp (D 6)+chartUp (D 4)*c.hw ≤ 15/16 ∧
  chartUp (D 7)+chartUp (D 5)*c.hw ≤ 15/16

instance (c : ChartInput) (D : Fin 8 → J) : Decidable (chartCheck c D) := by
  unfold chartCheck
  infer_instance

def chartRadiusM (c : ChartInput) (D : Fin 8 → J) : ℚ :=
  c.rm*(chartUp (D 6)+chartUp (D 4)*c.hw+chartUp (D 0)+chartUp (D 1))

def chartRadiusL (c : ChartInput) (D : Fin 8 → J) : ℚ :=
  c.rl*(chartUp (D 7)+chartUp (D 5)*c.hw+chartUp (D 2)+chartUp (D 3))

private theorem chart_up_sound {a : J} {x : ℝ} (ha : Encl 0 a x) (hok : a.ok = true) :
    |x| ≤ (chartUp a : ℝ) := by
  have h := ha.abs_le (abs_zero.le.trans zero_le_one) hok
  rw [abs_mul, abs_of_pos spos] at h
  push_cast [chartUp]
  exact (le_div_iff₀ spos).mpr (by simpa only [mul_comm] using h)

private theorem chart_hw_cast (c : ChartInput) :
    (c.hw : ℝ) = max |(c.wa:ℝ)-c.wc| |(c.wb:ℝ)-c.wc| := by
  unfold ChartInput.hw
  push_cast
  exact_mod_cast (rfl : max |c.wa-c.wc| |c.wb-c.wc| = _)

set_option maxHeartbeats 1400000 in
theorem chartCheck_sound
    (lit : ℚ → J) (hlit : ∀ q : ℚ, Encl 0 (lit q) (q : ℝ))
    (c : ChartInput) (V : Fin 8 → J) (Z : Fin 2 → J)
    (F G Fm Fl Fw Gm Gl Gw : ℝ → ℝ → ℝ → ℝ)
    (hc : chartCheck c (chartIntervals lit c V Z))
    (hFm : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => F x l w) (Fm m l w) m)
    (hFl : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => F m x w) (Fl m l w) l)
    (hGm : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => G x l w) (Gm m l w) m)
    (hGl : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => G m x w) (Gl m l w) l)
    (hcF : ∀ m l, ContinuousOn (F m l) (Icc (c.wa:ℝ) c.wb))
    (hcG : ∀ m l, ContinuousOn (G m l) (Icc (c.wa:ℝ) c.wb))
    (hFw : ∀ m l w, 0 < w → HasDerivAt (F m l) (Fw m l w) w)
    (hGw : ∀ m l w, 0 < w → HasDerivAt (G m l) (Gw m l w) w)
    (hV : ∀ m ∈ Icc ((c.cm:ℝ)-c.rm) ((c.cm:ℝ)+c.rm),
      ∀ l ∈ Icc ((c.cl:ℝ)-c.rl) ((c.cl:ℝ)+c.rl), ∀ w ∈ Icc (c.wa:ℝ) c.wb,
      ∀ i : Fin 8, Encl 0 (V i) (![F m l w,G m l w,Fm m l w,Fl m l w,Fw m l w,
        Gm m l w,Gl m l w,Gw m l w] i))
    (hZ : ∀ i : Fin 2, Encl 0 (Z i) (![F c.cm c.cl c.wc,G c.cm c.cl c.wc] i)) :
    let D := chartIntervals lit c V Z
    ∃ m l : ℝ → ℝ, ContinuousOn m (Icc (c.wa:ℝ) c.wb) ∧ ContinuousOn l (Icc (c.wa:ℝ) c.wb) ∧
      ∀ w ∈ Icc (c.wa:ℝ) c.wb,
        m w ∈ Icc ((c.cm:ℝ)-c.rm) ((c.cm:ℝ)+c.rm) ∧
        l w ∈ Icc ((c.cl:ℝ)-c.rl) ((c.cl:ℝ)+c.rl) ∧
        F (m w) (l w) w = 0 ∧ G (m w) (l w) w = 0 ∧
        |m w - c.cm| ≤ (chartRadiusM c D : ℝ) ∧
        |l w - c.cl| ≤ (chartRadiusL c D : ℝ) ∧
        ∀ m' ∈ Icc ((c.cm:ℝ)-c.rm) ((c.cm:ℝ)+c.rm),
          ∀ l' ∈ Icc ((c.cl:ℝ)-c.rl) ((c.cl:ℝ)+c.rl),
            F m' l' w = 0 → G m' l' w = 0 → m' = m w ∧ l' = l w := by
  let D := chartIntervals lit c V Z
  let A (i : Fin 8) : ℝ := chartUp (D i)
  obtain ⟨hok,hrm,hrl,hwa,hwc₁,hwc₂,hdet,hn,hr₀,hr₁,hc₀,hc₁⟩ := hc
  have ht : |(0:ℝ)| ≤ 1 := by norm_num
  have ha (i : Fin 8) : 0 ≤ A i := by dsimp [A,D]; exact_mod_cast hn i
  have hcast₀ : A 0+A 1 ≤ (1/16 : ℝ) := by
    simpa only [A,D,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
      using (Rat.cast_le.mpr hr₀ : (↑_ : ℝ) ≤ ↑_)
  have hcast₁ : A 2+A 3 ≤ (1/16 : ℝ) := by
    simpa only [A,D,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
      using (Rat.cast_le.mpr hr₁ : (↑_ : ℝ) ≤ ↑_)
  have hb m (hm : m ∈ Icc ((c.cm:ℝ)-c.rm) ((c.cm:ℝ)+c.rm))
      l (hl : l ∈ Icc ((c.cl:ℝ)-c.rl) ((c.cl:ℝ)+c.rl)) w (hw : w ∈ Icc (c.wa:ℝ) c.wb) :
      |1-((c.b00:ℝ)*Fm m l w+c.b01*Gm m l w)| ≤ A 0 ∧
      |((c.b00:ℝ)*Fl m l w+c.b01*Gl m l w)*c.rl/c.rm| ≤ A 1 ∧
      |((c.b10:ℝ)*Fm m l w+c.b11*Gm m l w)*c.rm/c.rl| ≤ A 2 ∧
      |1-((c.b10:ℝ)*Fl m l w+c.b11*Gl m l w)| ≤ A 3 ∧
      |((c.b00:ℝ)*Fw m l w+c.b01*Gw m l w)/c.rm| ≤ A 4 ∧
      |((c.b10:ℝ)*Fw m l w+c.b11*Gw m l w)/c.rl| ≤ A 5 := by
    let E := hV m hm l hl w hw
    have fm : Encl 0 (V 2) (Fm m l w) := E 2
    have fl : Encl 0 (V 3) (Fl m l w) := E 3
    have fw : Encl 0 (V 4) (Fw m l w) := E 4
    have gm : Encl 0 (V 5) (Gm m l w) := E 5
    have gl : Encl 0 (V 6) (Gl m l w) := E 6
    have gw : Encl 0 (V 7) (Gw m l w) := E 7
    let b00 := hlit c.b00
    let b01 := hlit c.b01
    let b10 := hlit c.b10
    let b11 := hlit c.b11
    let rm := hlit c.rm
    let rl := hlit c.rl
    have one : Encl 0 (1:J) (1:ℝ) := Encl.lit 0 1
    exact ⟨chart_up_sound (a := D 0) (one.sub ((b00.mul fm ht).add (b01.mul gm ht))) (hok 0),
      chart_up_sound (a := D 1) ((((b00.mul fl ht).add (b01.mul gl ht)).mul rl ht).div rm (by norm_num)) (hok 1),
      chart_up_sound (a := D 2) ((((b10.mul fm ht).add (b11.mul gm ht)).mul rm ht).div rl (by norm_num)) (hok 2),
      chart_up_sound (a := D 3) (one.sub ((b10.mul fl ht).add (b11.mul gl ht))) (hok 3),
      chart_up_sound (a := D 4) (((b00.mul fw ht).add (b01.mul gw ht)).div rm (by norm_num)) (hok 4),
      chart_up_sound (a := D 5) (((b10.mul fw ht).add (b11.mul gw ht)).div rl (by norm_num)) (hok 5)⟩
  have z₀ : Encl 0 (Z 0) (F c.cm c.cl c.wc) := hZ 0
  have z₁ : Encl 0 (Z 1) (G c.cm c.cl c.wc) := hZ 1
  have r₀ : |((c.b00:ℝ)*F c.cm c.cl c.wc+c.b01*G c.cm c.cl c.wc)/c.rm| ≤ A 6 := chart_up_sound (a := D 6)
    ((((hlit c.b00).mul z₀ ht).add ((hlit c.b01).mul z₁ ht)).div (hlit c.rm) (by norm_num)) (hok 6)
  have r₁ : |((c.b10:ℝ)*F c.cm c.cl c.wc+c.b11*G c.cm c.cl c.wc)/c.rl| ≤ A 7 := chart_up_sound (a := D 7)
    ((((hlit c.b10).mul z₀ ht).add ((hlit c.b11).mul z₁ ht)).div (hlit c.rl) (by norm_num)) (hok 7)
  have hs₀ : A 6 + A 4 * (c.hw:ℝ) ≤ (15/16:ℝ) := by
    simpa only [A,D,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
      using (Rat.cast_le.mpr hc₀ : (↑_ : ℝ) ≤ ↑_)
  have hs₁ : A 7 + A 5 * (c.hw:ℝ) ≤ (15/16:ℝ) := by
    simpa only [A,D,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
      using (Rat.cast_le.mpr hc₁ : (↑_ : ℝ) ≤ ↑_)
  have hcr₀ : |((c.b00:ℝ)*F c.cm c.cl c.wc+c.b01*G c.cm c.cl c.wc)/c.rm| +
      A 4 * max |(c.wa:ℝ)-c.wc| |(c.wb:ℝ)-c.wc| ≤ 1-((1/16:NNReal):ℝ) := by
    rw [← chart_hw_cast]
    norm_num only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
    linarith only [r₀,hs₀]
  have hcr₁ : |((c.b10:ℝ)*F c.cm c.cl c.wc+c.b11*G c.cm c.cl c.wc)/c.rl| +
      A 5 * max |(c.wa:ℝ)-c.wc| |(c.wb:ℝ)-c.wc| ≤ 1-((1/16:NNReal):ℝ) := by
    rw [← chart_hw_cast]
    norm_num only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
    linarith only [r₁,hs₁]
  have hRm : (chartRadiusM c D : ℝ) = c.rm*(A 6+A 4*(c.hw:ℝ)+A 0+A 1) := by
    push_cast [chartRadiusM]
    rfl
  have hRl : (chartRadiusL c D : ℝ) = c.rl*(A 7+A 5*(c.hw:ℝ)+A 2+A 3) := by
    push_cast [chartRadiusL]
    rfl
  obtain ⟨m,l,hm,hl,hall⟩ := rectangle_chart F G Fm Fl Fw Gm Gl Gw
    c.b00 c.b01 c.b10 c.b11 c.cm c.cl c.rm c.rl c.wa c.wb c.wc
    (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) (1/16:NNReal)
    (by norm_num) (by exact_mod_cast hrm) (by exact_mod_cast hrl)
    (by exact_mod_cast hdet) (by exact_mod_cast hwa)
    ⟨by exact_mod_cast hwc₁, by exact_mod_cast hwc₂⟩ (ha 4) (ha 5)
    (by push_cast; exact hcast₀) (by push_cast; exact hcast₁) (ha 0) (ha 1) (ha 2) (ha 3)
    hcr₀ hcr₁ hFm hFl hGm hGl hcF hcG hFw hGw hb
  refine ⟨m,l,hm,hl,?_⟩
  intro w hw
  obtain ⟨em,el,ef,eg,sm,sl,hu⟩ := hall w hw
  refine ⟨em,el,ef,eg,?_,?_,hu⟩
  · rw [hRm]
    rw [← chart_hw_cast] at sm
    exact sm.trans (mul_le_mul_of_nonneg_left (by linarith only [r₀]) (by exact_mod_cast hrm.le))
  · rw [hRl]
    rw [← chart_hw_cast] at sl
    exact sl.trans (mul_le_mul_of_nonneg_left (by linarith only [r₁]) (by exact_mod_cast hrl.le))

/-- All Cramer signs are tested against independently chosen derivative values. -/
def rootSignCheck (V : Fin 8 → J) : Bool :=
  (V 3 * V 5 - V 2 * V 6).pos &&
  (V 6 * V 4 - V 3 * V 7).pos &&
  (V 2 * V 7 - V 5 * V 4).pos && (V 3).pos

theorem rootDet_neg (V : Fin 8 → J) (h : (V 3 * V 5 - V 2 * V 6).pos = true)
    {A B D E : ℝ} (hA : Encl 0 (V 2) A) (hB : Encl 0 (V 3) B)
    (hD : Encl 0 (V 5) D) (hE : Encl 0 (V 6) E) :
    A*E-B*D < 0 := by
  have ht : |(0:ℝ)| ≤ 1 := by norm_num
  have hs := ((hB.mul hD ht).sub (hA.mul hE ht)).positive ht h
  linarith only [hs]

theorem rootSignCheck_sound
    (c : ChartInput) (V : Fin 8 → J) (hs : rootSignCheck V = true)
    (F G Fm Fl Fw Gm Gl Gw : ℝ → ℝ → ℝ → ℝ) (hwa : 0 ≤ c.wa)
    (hFm : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => F x l w) (Fm m l w) m)
    (hFl : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => F m x w) (Fl m l w) l)
    (hGm : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => G x l w) (Gm m l w) m)
    (hGl : ∀ m l w, 0 ≤ w → HasDerivAt (fun x => G m x w) (Gl m l w) l)
    (hcF : ∀ m l, ContinuousOn (F m l) (Icc (c.wa:ℝ) c.wb))
    (hcG : ∀ m l, ContinuousOn (G m l) (Icc (c.wa:ℝ) c.wb))
    (hFw : ∀ m l w, 0 < w → HasDerivAt (F m l) (Fw m l w) w)
    (hGw : ∀ m l w, 0 < w → HasDerivAt (G m l) (Gw m l w) w)
    (hV : ∀ m ∈ Icc ((c.cm:ℝ)-c.rm) ((c.cm:ℝ)+c.rm),
      ∀ l ∈ Icc ((c.cl:ℝ)-c.rl) ((c.cl:ℝ)+c.rl), ∀ w ∈ Icc (c.wa:ℝ) c.wb,
      ∀ i : Fin 8, Encl 0 (V i) (![F m l w,G m l w,Fm m l w,Fl m l w,Fw m l w,
        Gm m l w,Gl m l w,Gw m l w] i))
    (m l : ℝ → ℝ)
    (hroot : ∀ w ∈ Icc (c.wa:ℝ) c.wb,
      m w ∈ Icc ((c.cm:ℝ)-c.rm) ((c.cm:ℝ)+c.rm) ∧
      l w ∈ Icc ((c.cl:ℝ)-c.rl) ((c.cl:ℝ)+c.rl) ∧
      F (m w) (l w) w = 0 ∧ G (m w) (l w) w = 0) :
    StrictMonoOn m (Icc (c.wa:ℝ) c.wb) ∧ StrictMonoOn l (Icc (c.wa:ℝ) c.wb) ∧
      ∀ w ∈ Icc (c.wa:ℝ) c.wb, 0 < Fl (m w) (l w) w := by
  simp only [rootSignCheck, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨hs₀,hs₁⟩,hs₂⟩,hs₃⟩ := hs
  have ht : |(0:ℝ)| ≤ 1 := by norm_num
  have hmono (w₁) (hw₁ : w₁ ∈ Icc (c.wa:ℝ) c.wb) (w₂) (hw₂ : w₂ ∈ Icc (c.wa:ℝ) c.wb)
      (hw : w₁ < w₂) : m w₁ < m w₂ ∧ l w₁ < l w₂ := by
    obtain ⟨hm₁,hl₁,hf₁,hg₁⟩ := hroot w₁ hw₁
    obtain ⟨hm₂,hl₂,hf₂,hg₂⟩ := hroot w₂ hw₂
    apply root_pair_monotone (by exact_mod_cast hwa) F G Fm Fl Fw Gm Gl Gw
      {x | Encl 0 (V 2) x} {x | Encl 0 (V 3) x} {x | Encl 0 (V 4) x}
      {x | Encl 0 (V 5) x} {x | Encl 0 (V 6) x} {x | Encl 0 (V 7) x}
      hFm hFl hGm hGl hcF hcG hFw hGw _ _ hm₁ hl₁ hw₁ hm₂ hl₂ hw₂ hw hf₁ hg₁ hf₂ hg₂
    · intro x hx y hy w hw
      let E := hV x hx y hy w hw
      exact ⟨E 2,E 3,E 4,E 5,E 6,E 7⟩
    · intro A hA B hB C hC D hD E hE H hH
      have a : Encl 0 (V 2) A := hA
      have b : Encl 0 (V 3) B := hB
      have cc : Encl 0 (V 4) C := hC
      have d : Encl 0 (V 5) D := hD
      have e : Encl 0 (V 6) E := hE
      have h : Encl 0 (V 7) H := hH
      have hm := ((e.mul cc ht).sub (b.mul h ht)).positive ht hs₁
      have hl := ((a.mul h ht).sub (d.mul cc ht)).positive ht hs₂
      exact ⟨rootDet_neg V hs₀ a b d e, by linarith only [hm], by linarith only [hl]⟩
  refine ⟨fun _ hw₁ _ hw₂ hw => (hmono _ hw₁ _ hw₂ hw).1,
    fun _ hw₁ _ hw₂ hw => (hmono _ hw₁ _ hw₂ hw).2, ?_⟩
  intro w hw
  obtain ⟨hm,hl,_,_⟩ := hroot w hw
  have en : Encl 0 (V 3) (Fl (m w) (l w) w) := hV _ hm _ hl w hw 3
  exact en.positive ht hs₃


/-! ## Concrete diagonal chart -/

abbrev rootF := Normalized.Fcoord C C1
abbrev rootG := Normalized.Gcoord C
abbrev rootFm := Normalized.Fcoord_m C C1 D
abbrev rootFl := Normalized.Fcoord_l C C1 D
abbrev rootFw := Normalized.Fcoord_w C C1 D
abbrev rootGm := Normalized.Gcoord_m C C1
abbrev rootGl := Normalized.Gcoord_l C C1
abbrev rootGw := Normalized.Gcoord_w C C1

def rootV (c : ChartInput) : Fin 8 → J := fun i => (fieldExpr i).interval
  (rootBoxes (c.cm-c.rm) (c.cm+c.rm) (c.cl-c.rl) (c.cl+c.rl) c.wa c.wb)

def rootZ (c : ChartInput) : Fin 2 → J := fun i =>
  (fieldExpr ⟨i.val, by omega⟩).interval (rootBoxes c.cm c.cm c.cl c.cl c.wc c.wc)

def rootD (c : ChartInput) : Fin 8 → J := chartIntervals literal c (rootV c) (rootZ c)

def RootCheck (c : ChartInput) : Prop :=
  chartCheck c (rootD c) ∧ rootSignCheck (rootV c) = true

instance (c : ChartInput) : Decidable (RootCheck c) := by
  unfold RootCheck
  infer_instance

theorem rootV_sound (c : ChartInput) (hwa : 0 ≤ c.wa)
    (m : ℝ) (hm : m ∈ Icc ((c.cm:ℝ)-c.rm) ((c.cm:ℝ)+c.rm))
    (l : ℝ) (hl : l ∈ Icc ((c.cl:ℝ)-c.rl) ((c.cl:ℝ)+c.rl))
    (w : ℝ) (hw : w ∈ Icc (c.wa:ℝ) c.wb) (i : Fin 8) :
    Encl 0 (rootV c i) (fieldReal m l w i) :=
  field_sound _ _ _ _ _ _ m l w
    (by simpa only [Rat.cast_sub, Rat.cast_add] using hm)
    (by simpa only [Rat.cast_sub, Rat.cast_add] using hl) hw
    ((show (0:ℝ) ≤ c.wa by exact_mod_cast hwa).trans hw.1) i

theorem rootZ_sound (c : ChartInput) (hwc : 0 ≤ c.wc) (i : Fin 2) :
    Encl 0 (rootZ c i) (![rootF c.cm c.cl c.wc, rootG c.cm c.cl c.wc] i) := by
  fin_cases i
  · exact field_sound _ _ _ _ _ _ c.cm c.cl c.wc ⟨le_rfl,le_rfl⟩ ⟨le_rfl,le_rfl⟩
      ⟨le_rfl,le_rfl⟩ (by exact_mod_cast hwc) (0:Fin 8)
  · exact field_sound _ _ _ _ _ _ c.cm c.cl c.wc ⟨le_rfl,le_rfl⟩ ⟨le_rfl,le_rfl⟩
      ⟨le_rfl,le_rfl⟩ (by exact_mod_cast hwc) (1:Fin 8)

theorem rootF_m_deriv (m l w : ℝ) : HasDerivAt (fun x => rootF x l w) (rootFm m l w) m :=
  Normalized.hasDerivAt_Fcoord_m C C1 D hasDerivAt_evenRemainder_zero hasDerivAt_evenRemainder_one m l w

theorem rootF_l_deriv (m l w : ℝ) : HasDerivAt (fun x => rootF m x w) (rootFl m l w) l :=
  Normalized.hasDerivAt_Fcoord_l C C1 D hasDerivAt_evenRemainder_zero hasDerivAt_evenRemainder_one m l w

theorem rootF_w_deriv (m l w : ℝ) (hw : 0 < w) : HasDerivAt (rootF m l) (rootFw m l w) w :=
  Normalized.hasDerivAt_Fcoord_w C C1 D hasDerivAt_evenRemainder_zero hasDerivAt_evenRemainder_one m l w hw

theorem rootG_m_deriv (m l w : ℝ) : HasDerivAt (fun x => rootG x l w) (rootGm m l w) m :=
  Normalized.hasDerivAt_Gcoord_m C C1 hasDerivAt_evenRemainder_zero m l w

theorem rootG_l_deriv (m l w : ℝ) : HasDerivAt (fun x => rootG m x w) (rootGl m l w) l :=
  Normalized.hasDerivAt_Gcoord_l C C1 hasDerivAt_evenRemainder_zero m l w

theorem rootG_w_deriv (m l w : ℝ) (hw : 0 < w) : HasDerivAt (rootG m l) (rootGw m l w) w :=
  Normalized.hasDerivAt_Gcoord_w C C1 hasDerivAt_evenRemainder_zero m l w hw

theorem rootF_w_continuous (m l : ℝ) : Continuous (rootF m l) :=
  Normalized.continuous_Fcoord_w C C1 D hasDerivAt_evenRemainder_zero hasDerivAt_evenRemainder_one m l

theorem rootG_w_continuous (m l : ℝ) : Continuous (rootG m l) :=
  Normalized.continuous_Gcoord_w C C1 hasDerivAt_evenRemainder_zero m l

structure RootChart (c : ChartInput) (m l : ℝ → ℝ) : Prop where
  m_cont : ContinuousOn m (Icc (c.wa:ℝ) c.wb)
  l_cont : ContinuousOn l (Icc (c.wa:ℝ) c.wb)
  m_mono : StrictMonoOn m (Icc (c.wa:ℝ) c.wb)
  l_mono : StrictMonoOn l (Icc (c.wa:ℝ) c.wb)
  point : ∀ w ∈ Icc (c.wa:ℝ) c.wb,
    m w ∈ Icc ((c.cm:ℝ)-c.rm) ((c.cm:ℝ)+c.rm) ∧
    l w ∈ Icc ((c.cl:ℝ)-c.rl) ((c.cl:ℝ)+c.rl) ∧
    rootF (m w) (l w) w = 0 ∧ rootG (m w) (l w) w = 0 ∧
    |m w-c.cm| ≤ (chartRadiusM c (rootD c):ℝ) ∧
    |l w-c.cl| ≤ (chartRadiusL c (rootD c):ℝ) ∧
    0 < rootFl (m w) (l w) w ∧
    ∀ m' ∈ Icc ((c.cm:ℝ)-c.rm) ((c.cm:ℝ)+c.rm),
      ∀ l' ∈ Icc ((c.cl:ℝ)-c.rl) ((c.cl:ℝ)+c.rl),
        rootF m' l' w = 0 → rootG m' l' w = 0 → m' = m w ∧ l' = l w

set_option maxHeartbeats 800000 in
theorem exists_rootChart (c : ChartInput) (h : RootCheck c) : ∃ m l, RootChart c m l := by
  have hc : chartCheck c (rootD c) := h.1
  have hwa : 0 ≤ c.wa := hc.2.2.2.1
  have hwc : 0 ≤ c.wc := hwa.trans hc.2.2.2.2.1
  have cf m l : ContinuousOn (rootF m l) (Icc (c.wa:ℝ) c.wb) :=
    (rootF_w_continuous m l).continuousOn
  have cg m l : ContinuousOn (rootG m l) (Icc (c.wa:ℝ) c.wb) :=
    (rootG_w_continuous m l).continuousOn
  obtain ⟨m,l,hm,hl,hroots⟩ := chartCheck_sound literal literal_sound c (rootV c) (rootZ c)
    rootF rootG rootFm rootFl rootFw rootGm rootGl rootGw hc
    (fun m l w _ => rootF_m_deriv m l w) (fun m l w _ => rootF_l_deriv m l w)
    (fun m l w _ => rootG_m_deriv m l w) (fun m l w _ => rootG_l_deriv m l w)
    cf cg rootF_w_deriv rootG_w_deriv (rootV_sound c hwa) (rootZ_sound c hwc)
  obtain ⟨hmm,hlm,hpos⟩ := rootSignCheck_sound c (rootV c) h.2
    rootF rootG rootFm rootFl rootFw rootGm rootGl rootGw hwa
    (fun m l w _ => rootF_m_deriv m l w) (fun m l w _ => rootF_l_deriv m l w)
    (fun m l w _ => rootG_m_deriv m l w) (fun m l w _ => rootG_l_deriv m l w)
    cf cg rootF_w_deriv rootG_w_deriv (rootV_sound c hwa) m l
    (fun w hw => by
      obtain ⟨hm,hl,hf,hg,_,_,_⟩ := hroots w hw
      exact ⟨hm,hl,hf,hg⟩)
  refine ⟨m,l,hm,hl,hmm,hlm,fun w hw => ?_⟩
  obtain ⟨hx,hy,hf,hg,hsx,hsy,hu⟩ := hroots w hw
  exact ⟨hx,hy,hf,hg,hsx,hsy,hpos w hw,hu⟩

theorem rootF_eq_kernel (m l w : ℝ) :
    rootF m l w = kernel l (m-Real.sqrt w,m+Real.sqrt w) :=
  Normalized.K_eq_kernel C C1 evenRemainder_cosh mul_evenRemainder_sinh
    (by norm_num [C1,evenRemainder_zero]) m l (Real.sqrt w)

theorem rootG_eq_gap (m l w : ℝ) :
    rootG m l w = gap l (m-Real.sqrt w,m+Real.sqrt w) :=
  Normalized.G_eq_gap C evenRemainder_cosh m l (Real.sqrt w)

theorem rootBeta_eq (m l w : ℝ) :
    boundaryBeta (m-Real.sqrt w,m+Real.sqrt w) l =
      -rootGl m l w / (l * rootFl m l w) :=
  Normalized.boundaryBeta_eq_normalized C C1 D
    hasDerivAt_evenRemainder_zero hasDerivAt_evenRemainder_one
    evenRemainder_cosh mul_evenRemainder_sinh (by norm_num [C1,evenRemainder_zero]) m l w

/-! ## Physical bounds for normalized-root charts -/

private theorem concrete_boundaryBeta (m l w : ℝ) :
    boundaryBeta (m-Real.sqrt w,m+Real.sqrt w) l =
      - Normalized.Gcoord_l C C1 m l w / (l * Normalized.Fcoord_l C C1 D m l w) := by
  apply Normalized.boundaryBeta_eq_normalized C C1 D hasDerivAt_evenRemainder_zero
    hasDerivAt_evenRemainder_one evenRemainder_cosh mul_evenRemainder_sinh
  norm_num [C1,evenRemainder_zero]

private theorem concrete_kernel_deriv (m l w : ℝ) :
    deriv (fun x => kernel x (m-Real.sqrt w,m+Real.sqrt w)) l =
      Normalized.Fcoord_l C C1 D m l w := by
  have hfun : (fun x => kernel x (m-Real.sqrt w,m+Real.sqrt w)) =
      (fun x => Normalized.Fcoord C C1 m x w) := by
    funext x
    exact (Normalized.K_eq_kernel C C1 evenRemainder_cosh mul_evenRemainder_sinh
      (by norm_num [C1,evenRemainder_zero]) m x (Real.sqrt w)).symm
  rw [hfun]
  exact (Normalized.hasDerivAt_Fcoord_l C C1 D hasDerivAt_evenRemainder_zero
    hasDerivAt_evenRemainder_one m l w).deriv

private theorem physical_root_geometry (m l w : ℝ)
    (hm : m ∈ Icc (14/100 : ℝ) (15/100))
    (hw : w ∈ Icc (0 : ℝ) (13/10000)) (hw' : 0 < w) (hl : 0 < l)
    (hF : Normalized.Fcoord C C1 m l w = 0) (hG : Normalized.Gcoord C m l w = 0) :
    let a := m-Real.sqrt w
    let b := m+Real.sqrt w
    (0 < a ∧ a < b ∧ a+b < 1/2 ∧ a ≤ 151/1000 ∧ z (a,b) < 33/1000) ∧
      boundaryRoot (a,b) l := by
  have hs : Real.sqrt w ≤ 4/100 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [hw.2]⟩
  have hs' := Real.sqrt_pos.mpr hw'
  have hsq := Real.sq_sqrt hw.1
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_⟩,hl,?_,?_⟩
  · linarith only [hm.1,hs]
  · linarith only [hs']
  · linarith only [hm.2]
  · linarith only [hm.2,hs']
  · unfold z
    dsimp only
    nlinarith only [hsq, hw.1, mul_nonneg (show 0 ≤ 15/100-m by linarith [hm.2])
      (show 0 ≤ 15/100+m by linarith [hm.1])]
  · rw [← Normalized.K_eq_kernel C C1 evenRemainder_cosh mul_evenRemainder_sinh
      (by norm_num [C1,evenRemainder_zero])]
    exact hF
  · rw [← Normalized.G_eq_gap C evenRemainder_cosh]
    exact hG

private theorem sqrt_interval {vLo vHi wa wb w : ℝ}
    (hl : 0 ≤ vLo) (hh : 0 ≤ vHi) (hlo : vLo^2 ≤ wa) (hhi : wb ≤ vHi^2)
    (hw : w ∈ Icc wa wb) : Real.sqrt w ∈ Icc vLo vHi := by
  exact ⟨by simpa only [Real.sqrt_sq hl] using Real.sqrt_le_sqrt (hlo.trans hw.1),
    Real.sqrt_le_iff.mpr ⟨hh, hw.2.trans hhi⟩⟩

private theorem physical_box_from_sqrt {ml mh vl vh m w : ℝ}
    (hm : m ∈ Icc ml mh) (hv : Real.sqrt w ∈ Icc vl vh) :
    m-Real.sqrt w ∈ Icc (ml-vh) (mh-vl) ∧
      m+Real.sqrt w ∈ Icc (ml+vl) (mh+vh) :=
  ⟨⟨sub_le_sub hm.1 hv.2,sub_le_sub hm.2 hv.1⟩,
    ⟨add_le_add hm.1 hv.1,add_le_add hm.2 hv.2⟩⟩

private theorem value_at_zero (cs : List ℤ) : value 0 cs = (cs.headD 0 : ℝ) := by
  cases cs <;> simp [value]

private theorem encl_range {j : J} {x : ℝ} (h : Encl 0 j x) (hj : j.ok = true) :
    x ∈ Icc (((j.c.headD 0 - j.r : ℤ) : ℝ)/(S : ℝ))
      (((j.c.headD 0 + j.r : ℤ) : ℝ)/(S : ℝ)) := by
  have hh := h hj
  rw [value_at_zero] at hh
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  constructor
  · rw [div_le_iff₀ spos,Int.cast_sub]
    linarith only [h₁]
  · rw [le_div_iff₀ spos,Int.cast_add]
    linarith only [h₂]


namespace Glue
/-- The first `n+1` charts, joined at the closed interval endpoints. -/
def glue {E : Type*} (g : ℕ → ℝ) (C : ℕ → ℝ → E) (n : ℕ) : ℝ → E := by
  classical
  exact Nat.rec (C 0) (fun k R x => if x ≤ g (k+1) then R x else C (k+1) x) n

@[simp] lemma glue_zero {E : Type*} (g : ℕ → ℝ) (C : ℕ → ℝ → E) :
    glue g C 0 = C 0 := rfl

lemma glue_succ {E : Type*} (g : ℕ → ℝ) (C : ℕ → ℝ → E) (n : ℕ) (x : ℝ) :
    glue g C (n+1) x = if x ≤ g (n+1) then glue g C n x else C (n+1) x := by
  classical
  rfl

/-- Compatibility is required only at adjacent endpoints. The grid need only
be monotone on the finite prefix in use; no assumptions outside it are needed. -/
lemma glue_eqOn {E : Type*} (g : ℕ → ℝ) (C : ℕ → ℝ → E) (n : ℕ)
    (hg : MonotoneOn g (Iic (n+1)))
    (hadj : ∀ i < n, C i (g (i+1)) = C (i+1) (g (i+1))) :
    ∀ i ≤ n, EqOn (glue g C n) (C i) (Icc (g i) (g (i+1))) := by
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    intro x hx
    rfl
  | succ n ih =>
    have hg' : MonotoneOn g (Iic (n+1)) := hg.mono (by intro k hk; exact hk.trans (Nat.le_succ _))
    have hprev := ih hg' (fun i hi => hadj i (Nat.lt_succ_of_lt hi))
    intro i hi x hx
    by_cases hin : i ≤ n
    · have hb : x ≤ g (n+1) := hx.2.trans
        (hg (by change i+1 ≤ n+1+1; omega) (by change n+1 ≤ n+1+1; omega)
          (Nat.add_le_add_right hin 1))
      rw [glue_succ, ite_eq_left hb]
      exact hprev i hin hx
    · have hieq : i = n+1 := by omega
      subst i
      rw [glue_succ]
      split_ifs with hxb
      · have he : x = g (n+1) := le_antisymm hxb hx.1
        subst x
        calc
          glue g C n (g (n+1)) = C n (g (n+1)) :=
            hprev n le_rfl ⟨hg (by change n ≤ n+1+1; omega)
              (by change n+1 ≤ n+1+1; omega) (Nat.le_succ n), le_rfl⟩
          _ = C (n+1) (g (n+1)) := hadj n (Nat.lt_succ_self n)
      · rfl

/-- Continuity on finitely many adjacent closed intervals implies continuity
on their union. -/
lemma continuousOn_grid {E : Type*} [TopologicalSpace E] (g : ℕ → ℝ) (R : ℝ → E)
    (n : ℕ) (hg : MonotoneOn g (Iic n))
    (hc : ∀ i < n, ContinuousOn R (Icc (g i) (g (i+1)))) :
    ContinuousOn R (Icc (g 0) (g n)) := by
  induction n with
  | zero => simpa only [Icc_self] using continuousOn_singleton R (g 0)
  | succ n ih =>
    have hg' : MonotoneOn g (Iic n) := hg.mono (by intro k hk; exact hk.trans (Nat.le_succ n))
    have hleft := ih hg' (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    have hright := hc n (Nat.lt_succ_self n)
    have h0n : g 0 ≤ g n := hg (by simp) (by change n ≤ n+1; omega) (Nat.zero_le n)
    have hnn : g n ≤ g (n+1) := hg (by change n ≤ n+1; omega) (by simp) (Nat.le_succ n)
    simpa only [Icc_union_Icc_eq_Icc h0n hnn] using
      hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

/-- Strict antitonicity is preserved across every adjacent chart boundary. -/
lemma strictAntiOn_grid {B : Type*} [Preorder B] (g : ℕ → ℝ) (f : ℝ → B)
    (n : ℕ) (hg : MonotoneOn g (Iic n))
    (hm : ∀ i < n, StrictAntiOn f (Icc (g i) (g (i+1)))) :
    StrictAntiOn f (Icc (g 0) (g n)) := by
  induction n with
  | zero => simpa only [Icc_self] using (Set.strictAntiOn_singleton (f := f) (a := g 0))
  | succ n ih =>
    have hg' : MonotoneOn g (Iic n) := hg.mono (by intro k hk; exact hk.trans (Nat.le_succ n))
    have hleft := ih hg' (fun i hi => hm i (Nat.lt_succ_of_lt hi))
    have hright := hm n (Nat.lt_succ_self n)
    have h0n : g 0 ≤ g n := hg (by simp) (by change n ≤ n+1; omega) (Nat.zero_le n)
    have hnn : g n ≤ g (n+1) := hg (by change n ≤ n+1; omega) (by simp) (Nat.le_succ n)
    simpa only [Icc_union_Icc_eq_Icc h0n hnn] using
      hleft.union hright (isGreatest_Icc h0n) (isLeast_Icc hnn)

lemma glue_continuousOn {E : Type*} [TopologicalSpace E]
    (g : ℕ → ℝ) (C : ℕ → ℝ → E) (n : ℕ)
    (hg : MonotoneOn g (Iic (n+1)))
    (hc : ∀ i ≤ n, ContinuousOn (C i) (Icc (g i) (g (i+1))))
    (hadj : ∀ i < n, C i (g (i+1)) = C (i+1) (g (i+1))) :
    ContinuousOn (glue g C n) (Icc (g 0) (g (n+1))) := by
  apply continuousOn_grid g _ (n+1) hg
  intro i hi
  exact (hc i (Nat.lt_succ_iff.mp hi)).congr
    (glue_eqOn g C n hg hadj i (Nat.lt_succ_iff.mp hi))

lemma glue_strictAntiOn {E B : Type*} [Preorder B]
    (g : ℕ → ℝ) (C : ℕ → ℝ → E) (q : E → B) (n : ℕ)
    (hg : MonotoneOn g (Iic (n+1)))
    (hm : ∀ i ≤ n, StrictAntiOn (fun x => q (C i x)) (Icc (g i) (g (i+1))))
    (hadj : ∀ i < n, C i (g (i+1)) = C (i+1) (g (i+1))) :
    StrictAntiOn (fun x => q (glue g C n x)) (Icc (g 0) (g (n+1))) := by
  apply strictAntiOn_grid g _ (n+1) hg
  intro i hi x hx y hy hxy
  have heq := glue_eqOn g C n hg hadj i (Nat.lt_succ_iff.mp hi)
  change q (glue g C n y) < q (glue g C n x)
  rw [heq hx, heq hy]
  exact hm i (Nat.lt_succ_iff.mp hi) hx hy hxy

/-- Increasing observables are preserved as well, by order duality. -/
lemma glue_strictMonoOn {E B : Type*} [Preorder B]
    (g : ℕ → ℝ) (C : ℕ → ℝ → E) (q : E → B) (n : ℕ)
    (hg : MonotoneOn g (Iic (n+1)))
    (hm : ∀ i ≤ n, StrictMonoOn (fun x => q (C i x)) (Icc (g i) (g (i+1))))
    (hadj : ∀ i < n, C i (g (i+1)) = C (i+1) (g (i+1))) :
    StrictMonoOn (fun x => q (glue g C n x)) (Icc (g 0) (g (n+1))) :=
  glue_strictAntiOn (B := Bᵒᵈ) g C q n hg hm hadj

lemma glue_left {E : Type*} (g : ℕ → ℝ) (C : ℕ → ℝ → E) (n : ℕ)
    (hg : MonotoneOn g (Iic (n+1)))
    (hadj : ∀ i < n, C i (g (i+1)) = C (i+1) (g (i+1))) :
    glue g C n (g 0) = C 0 (g 0) := by
  apply glue_eqOn g C n hg hadj 0 (Nat.zero_le _)
  exact ⟨le_rfl, hg (by simp) (by change 1 ≤ n+1; omega) (Nat.zero_le _)⟩

lemma glue_right {E : Type*} (g : ℕ → ℝ) (C : ℕ → ℝ → E) (n : ℕ)
    (hg : MonotoneOn g (Iic (n+1)))
    (hadj : ∀ i < n, C i (g (i+1)) = C (i+1) (g (i+1))) :
    glue g C n (g (n+1)) = C n (g (n+1)) := by
  apply glue_eqOn g C n hg hadj n le_rfl
  exact ⟨hg (by change n ≤ n+1; omega) (by simp) (Nat.le_succ _), le_rfl⟩

lemma biUnion_grid_Icc (g : ℕ → ℝ) (n : ℕ) (hg : MonotoneOn g (Iic (n+1))) :
    (⋃ i ∈ Finset.range (n+1), Icc (g i) (g (i+1))) = Icc (g 0) (g (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hg' : MonotoneOn g (Iic (n+1)) := hg.mono (by intro k hk; exact hk.trans (Nat.le_succ _))
    rw [Finset.range_add_one, Finset.set_biUnion_insert, ih hg', union_comm]
    exact Icc_union_Icc_eq_Icc
      (hg (by simp) (by change n+1 ≤ n+1+1; omega) (Nat.zero_le _))
      (hg (by change n+1 ≤ n+1+1; omega) (by simp) (Nat.le_succ _))

/-- All pointwise properties pass to the glued chart by choosing a covering
closed chart; overlap endpoints cause no exceptional case. -/
lemma glue_forall {E : Type*} (g : ℕ → ℝ) (C : ℕ → ℝ → E) (n : ℕ)
    (hg : MonotoneOn g (Iic (n+1)))
    (hadj : ∀ i < n, C i (g (i+1)) = C (i+1) (g (i+1)))
    (P : ℝ → E → Prop)
    (hP : ∀ i ≤ n, ∀ x ∈ Icc (g i) (g (i+1)), P x (C i x)) :
    ∀ x ∈ Icc (g 0) (g (n+1)), P x (glue g C n x) := by
  intro x hx
  rw [← biUnion_grid_Icc g n hg] at hx
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [glue_eqOn g C n hg hadj i hin hx]
  exact hP i hin x hx

/-- Ready-to-use two-coordinate arc gluing, indexed by `n+1` charts. -/
theorem exists_glued_arc (g : ℕ → ℝ) (C : ℕ → ℝ → ℝ × ℝ) (n : ℕ)
    (hg : MonotoneOn g (Iic (n+1)))
    (hc : ∀ i ≤ n, ContinuousOn (C i) (Icc (g i) (g (i+1))))
    (hm : ∀ i ≤ n, StrictAntiOn (fun x => (C i x).2) (Icc (g i) (g (i+1))))
    (hadj : ∀ i < n, C i (g (i+1)) = C (i+1) (g (i+1))) :
    ∃ R : ℝ → ℝ × ℝ,
      ContinuousOn R (Icc (g 0) (g (n+1))) ∧
      StrictAntiOn (fun x => (R x).2) (Icc (g 0) (g (n+1))) ∧
      (∀ i ≤ n, EqOn R (C i) (Icc (g i) (g (i+1)))) := by
  exact ⟨glue g C n, glue_continuousOn g C n hg hc hadj,
    glue_strictAntiOn g C Prod.snd n hg hm hadj, glue_eqOn g C n hg hadj⟩

/-- Count-indexed interface: `N` is the number of charts, e.g. `N = 380`. -/
theorem exists_glued_arc_of_count (N : ℕ) (hN : 0 < N)
    (g : ℕ → ℝ) (C : ℕ → ℝ → ℝ × ℝ)
    (hg : MonotoneOn g (Iic N))
    (hc : ∀ i < N, ContinuousOn (C i) (Icc (g i) (g (i+1))))
    (hm : ∀ i < N, StrictAntiOn (fun x => (C i x).2) (Icc (g i) (g (i+1))))
    (hadj : ∀ i, i+1 < N → C i (g (i+1)) = C (i+1) (g (i+1))) :
    ∃ R : ℝ → ℝ × ℝ,
      ContinuousOn R (Icc (g 0) (g N)) ∧
      StrictAntiOn (fun x => (R x).2) (Icc (g 0) (g N)) ∧
      (∀ i < N, EqOn R (C i) (Icc (g i) (g (i+1)))) := by
  cases N with
  | zero => exact (Nat.lt_irrefl 0 hN).elim
  | succ n =>
    obtain ⟨R, hRc, hRm, hReq⟩ := exists_glued_arc g C n hg
      (fun i hi => hc i (Nat.lt_succ_iff.mpr hi))
      (fun i hi => hm i (Nat.lt_succ_iff.mpr hi))
      (fun i hi => hadj i (Nat.succ_lt_succ hi))
    exact ⟨R, hRc, hRm, fun i hi => hReq i (Nat.lt_succ_iff.mp hi)⟩

end Glue

namespace Physical
/-- A continuous strictly increasing real interval chart has a continuous,
strictly increasing inverse on its endpoint range. Outside the range the
inverse is harmlessly extended by its left endpoint. -/
theorem exists_interval_inverse {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    ∃ V : ℝ → ℝ,
      MapsTo V (Icc (f a) (f b)) (Icc a b) ∧
      (∀ y ∈ Icc (f a) (f b), f (V y) = y) ∧
      (∀ x ∈ Icc a b, V (f x) = x) ∧
      ContinuousOn V (Icc (f a) (f b)) ∧
      StrictMonoOn V (Icc (f a) (f b)) := by
  classical
  let e : Icc a b ≃o Icc (f a) (f b) :=
    (hm.orderIso f (Icc a b)).trans
      (Set.orderIsoOfEq _ _ (hf.image_Icc_of_monotoneOn hab hm.monotoneOn))
  have he (x : Icc a b) : (e x : ℝ) = f x := rfl
  let V : ℝ → ℝ := fun y => if hy : y ∈ Icc (f a) (f b) then (e.symm ⟨y, hy⟩ : ℝ) else a
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    simp only [V, dite_eq_left hy]
    exact (e.symm ⟨y, hy⟩).property
  · intro y hy
    simp only [V, dite_eq_left hy]
    have h := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    simpa only [he] using h
  · intro x hx
    have hx' : f x ∈ Icc (f a) (f b) := (e ⟨x, hx⟩).property
    simp only [V, dite_eq_left hx']
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  · rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp e.symm.continuous using 1
    funext y
    simp only [Set.domRestrict, V, dite_eq_left y.property, Function.comp_apply]
  · intro x hx y hy hxy
    simp only [V, dite_eq_left hx, dite_eq_left hy]
    exact e.symm.strictMono (show (⟨x, hx⟩ : Icc (f a) (f b)) < ⟨y, hy⟩ from hxy)


open FivePointMonotone.PhaseDiagram.Domain

/-- Reparametrize a normalized monotone root chart by its deep physical coordinate. -/
theorem physical_arc (m l : ℝ → ℝ) (wEnd s l0 t : ℝ)
    (hwEnd : 0 < wEnd) (hm : ContinuousOn m (Icc 0 wEnd))
    (hl : ContinuousOn l (Icc 0 wEnd))
    (hm' : StrictMonoOn m (Icc 0 wEnd)) (hl' : StrictMonoOn l (Icc 0 wEnd))
    (hm0 : m 0 = s) (hl0 : l 0 = l0) (hst : s ≤ t) (ht : t ≤ m wEnd + Real.sqrt wEnd)
    (checks : ∀ w ∈ Icc 0 wEnd, 0 < w →
      let a := m w - Real.sqrt w
      let b := m w + Real.sqrt w
      (0 < a ∧ a < b ∧ a+b < 1/2 ∧ a ≤ 151/1000 ∧ z (a,b) < 33/1000) ∧
      boundaryRoot (a,b) (l w) ∧ LocalArcSigns (a,b) (l w) ∧ ExteriorArcSigns (a,b) (l w)) :
    ∃ A L, CertifiedArc s s t A L ∧ A s = s ∧ L s = l0 := by
  let b : ℝ → ℝ := fun w => m w + Real.sqrt w
  have hb0 : b 0 = s := by simp [b,hm0]
  have hb : ContinuousOn b (Icc 0 wEnd) := hm.add Real.continuous_sqrt.continuousOn
  have hb' : StrictMonoOn b (Icc 0 wEnd) :=
    fun _ hx _ hy hxy => add_lt_add_of_lt_of_le (hm' hx hy hxy) (Real.sqrt_le_sqrt hxy.le)
  obtain ⟨V, hvmap, hvright, hvleft, hvcont, hvmono⟩ := exists_interval_inverse hwEnd.le hb hb'
  have hsubset : Icc s t ⊆ Icc (b 0) (b wEnd) := by
    rw [hb0]
    exact Icc_subset_Icc le_rfl ht
  have hvmap' : MapsTo V (Icc s t) (Icc 0 wEnd) := fun _ hx => hvmap (hsubset hx)
  have hv0 : V s = 0 := by rw [← hb0]; exact hvleft 0 ⟨le_rfl,hwEnd.le⟩
  have hvc := hvcont.mono hsubset
  let A : ℝ → ℝ := fun x => m (V x) - Real.sqrt (V x)
  let L : ℝ → ℝ := l ∘ V
  have hAc : ContinuousOn A (Icc s t) :=
    (hm.comp hvc hvmap').sub (Real.continuous_sqrt.comp_continuousOn hvc)
  have hLc : ContinuousOn L (Icc s t) := hl.comp hvc hvmap'
  have hLm : StrictMonoOn L (Icc s t) :=
    fun _ hx _ hy hxy => hl' (hvmap' hx) (hvmap' hy) (hvmono (hsubset hx) (hsubset hy) hxy)
  refine ⟨A,L,⟨hAc,hLc,hLm,?_⟩,by simp [A,hv0,hm0],by simp [L,hv0,hl0]⟩
  intro x hx hxs _hxhalf
  have hVpos : 0 < V x := by
    rw [← hv0]
    exact hvmono (hsubset (show s ∈ Icc s t from ⟨le_rfl,hst⟩)) (hsubset hx) hxs
  have hp : m (V x) + Real.sqrt (V x) = x := hvright x (hsubset hx)
  have hc := checks (V x) (hvmap' hx) hVpos
  dsimp only at hc
  rw [hp] at hc
  exact hc


end Physical

/-! ## Adjacent diagonal charts agree -/

def adjacentV (c d : ChartInput) : Fin 8 → J := fun i =>
  (fieldExpr i).interval (rootBoxes
    (min (c.cm-c.rm) (d.cm-d.rm)) (max (c.cm+c.rm) (d.cm+d.rm))
    (min (c.cl-c.rl) (d.cl-d.rl)) (max (c.cl+c.rl) (d.cl+d.rl)) c.wb c.wb)

def AdjacentCheck (c d : ChartInput) : Prop :=
  0 ≤ c.wb ∧ c.wa ≤ c.wb ∧ d.wa ≤ d.wb ∧ c.wb = d.wa ∧
    ((adjacentV c d 3)*(adjacentV c d 5)-(adjacentV c d 2)*(adjacentV c d 6)).pos = true

instance (c d : ChartInput) : Decidable (AdjacentCheck c d) := by
  unfold AdjacentCheck
  infer_instance

theorem adjacentCharts_eq (c d : ChartInput) (h : AdjacentCheck c d)
    {m l n k : ℝ → ℝ} (hc : RootChart c m l) (hd : RootChart d n k) :
    (m c.wb,l c.wb) = (n c.wb,k c.wb) := by
  obtain ⟨hw0,hwc,hwd,he,hdet⟩ := h
  have hcc : (c.wb : ℝ) ∈ Icc (c.wa : ℝ) (c.wb : ℝ) := ⟨by exact_mod_cast hwc,le_rfl⟩
  have hdd : (c.wb : ℝ) ∈ Icc (d.wa : ℝ) (d.wb : ℝ) := by
    rw [he]
    exact ⟨le_rfl,by exact_mod_cast hwd⟩
  obtain ⟨hm,hl,hf,hg,_,_,_,_⟩ := hc.point c.wb hcc
  obtain ⟨hn,hk,hF,hG,_,_,_,_⟩ := hd.point c.wb hdd
  let ma := min (c.cm-c.rm) (d.cm-d.rm)
  let mb := max (c.cm+c.rm) (d.cm+d.rm)
  let la := min (c.cl-c.rl) (d.cl-d.rl)
  let lb := max (c.cl+c.rl) (d.cl+d.rl)
  have hm' : m c.wb ∈ Icc (ma:ℝ) (mb:ℝ) := by
    exact ⟨(by exact_mod_cast min_le_left (c.cm-c.rm) (d.cm-d.rm) :
      (ma:ℝ) ≤ c.cm-c.rm).trans hm.1,
      hm.2.trans (by exact_mod_cast le_max_left (c.cm+c.rm) (d.cm+d.rm))⟩
  have hl' : l c.wb ∈ Icc (la:ℝ) (lb:ℝ) := by
    exact ⟨(by exact_mod_cast min_le_left (c.cl-c.rl) (d.cl-d.rl) :
      (la:ℝ) ≤ c.cl-c.rl).trans hl.1,
      hl.2.trans (by exact_mod_cast le_max_left (c.cl+c.rl) (d.cl+d.rl))⟩
  have hn' : n c.wb ∈ Icc (ma:ℝ) (mb:ℝ) := by
    exact ⟨(by exact_mod_cast min_le_right (c.cm-c.rm) (d.cm-d.rm) :
      (ma:ℝ) ≤ d.cm-d.rm).trans hn.1,
      hn.2.trans (by exact_mod_cast le_max_right (c.cm+c.rm) (d.cm+d.rm))⟩
  have hk' : k c.wb ∈ Icc (la:ℝ) (lb:ℝ) := by
    exact ⟨(by exact_mod_cast min_le_right (c.cl-c.rl) (d.cl-d.rl) :
      (la:ℝ) ≤ d.cl-d.rl).trans hk.1,
      hk.2.trans (by exact_mod_cast le_max_right (c.cl+c.rl) (d.cl+d.rl))⟩
  let V := adjacentV c d
  have en (m' : ℝ) (hm' : m' ∈ Icc (ma:ℝ) (mb:ℝ)) (l' : ℝ) (hl' : l' ∈ Icc (la:ℝ) (lb:ℝ)) (i : Fin 8) :
      Encl 0 (V i) (fieldReal m' l' c.wb i) :=
    field_sound ma mb la lb c.wb c.wb m' l' c.wb hm' hl' ⟨le_rfl,le_rfl⟩ (by exact_mod_cast hw0) i
  obtain ⟨e1,e2⟩ := rectangle_unique
      (fun x y => rootF x y c.wb) (fun x y => rootG x y c.wb)
      (fun x y => rootFm x y c.wb) (fun x y => rootFl x y c.wb)
      (fun x y => rootGm x y c.wb) (fun x y => rootGl x y c.wb)
      {x | Encl 0 (V 2) x} {x | Encl 0 (V 3) x} {x | Encl 0 (V 5) x} {x | Encl 0 (V 6) x}
      (fun x y => rootF_m_deriv x y c.wb) (fun x y => rootF_l_deriv x y c.wb)
      (fun x y => rootG_m_deriv x y c.wb) (fun x y => rootG_l_deriv x y c.wb)
      (fun x hx y hy => ⟨en x hx y hy 2,en x hx y hy 3,en x hx y hy 5,en x hx y hy 6⟩)
      (fun _ a _ b _ dd _ e => (rootDet_neg V hdet a b dd e).ne)
      hm' hl' hn' hk' hf hg hF hG
  exact Prod.ext e1 e2

/-- Glue certified charts and retain any pointwise property of their root pairs. -/
theorem exists_diagonal_glue (n : ℕ) (g : ℕ → ℝ) (c : ℕ → ChartInput)
    (hg : MonotoneOn g (Iic (n+1)))
    (links : ∀ i ≤ n, ((c i).wa : ℝ) = g i ∧ ((c i).wb : ℝ) = g (i+1))
    (cert : ∀ i ≤ n, RootCheck (c i))
    (adj : ∀ i < n, AdjacentCheck (c i) (c (i+1)))
    (P : ℝ → ℝ × ℝ → Prop)
    (hP : ∀ i ≤ n, ∀ m l, RootChart (c i) m l →
      ∀ w ∈ Icc (g i) (g (i+1)), P w (m w,l w)) :
    ∃ R : ℝ → ℝ × ℝ,
      ContinuousOn R (Icc (g 0) (g (n+1))) ∧
      StrictMonoOn (fun w => (R w).1) (Icc (g 0) (g (n+1))) ∧
      StrictMonoOn (fun w => (R w).2) (Icc (g 0) (g (n+1))) ∧
      (∀ i ≤ n, ∃ m l, RootChart (c i) m l ∧ EqOn R (fun w => (m w,l w)) (Icc (g i) (g (i+1)))) ∧
      ∀ w ∈ Icc (g 0) (g (n+1)), P w (R w) := by
  classical
  have hes (i : ℕ) (hi : i ≤ n) := exists_rootChart (c i) (cert i hi)
  let rs (i : ℕ) : ℝ → ℝ × ℝ := fun w =>
    if hi : i ≤ n then ((hes i hi).choose w,(hes i hi).choose_spec.choose w) else (0,0)
  have er (i) (hi : i ≤ n) (w) :
      rs i w = ((hes i hi).choose w,(hes i hi).choose_spec.choose w) := by simp [rs,hi]
  have rC (i) (hi : i ≤ n) :
      RootChart (c i) (hes i hi).choose (hes i hi).choose_spec.choose :=
    (hes i hi).choose_spec.choose_spec
  have hcont (i) (hi : i ≤ n) : ContinuousOn (rs i) (Icc (g i) (g (i+1))) := by
    rw [← (links i hi).1, ← (links i hi).2]
    exact ((rC i hi).m_cont.prodMk (rC i hi).l_cont).congr (fun w _ => er i hi w)
  have hm (i) (hi : i ≤ n) : StrictMonoOn (fun w => (rs i w).1) (Icc (g i) (g (i+1))) := by
    rw [← (links i hi).1, ← (links i hi).2]
    intro x hx y hy hxy
    change (rs i x).1 < (rs i y).1
    rw [er i hi x, er i hi y]
    exact (rC i hi).m_mono hx hy hxy
  have hl (i) (hi : i ≤ n) : StrictMonoOn (fun w => (rs i w).2) (Icc (g i) (g (i+1))) := by
    rw [← (links i hi).1, ← (links i hi).2]
    intro x hx y hy hxy
    change (rs i x).2 < (rs i y).2
    rw [er i hi x, er i hi y]
    exact (rC i hi).l_mono hx hy hxy
  have ha (i) (hi : i < n) : rs i (g (i+1)) = rs (i+1) (g (i+1)) := by
    have hj : i+1 ≤ n := hi
    rw [er i hi.le, er (i+1) hj, ← (links i hi.le).2]
    exact adjacentCharts_eq (c i) (c (i+1)) (adj i hi) (rC i hi.le) (rC (i+1) hj)
  refine ⟨Glue.glue g rs n, Glue.glue_continuousOn g rs n hg hcont ha,
    Glue.glue_strictMonoOn g rs Prod.fst n hg hm ha, Glue.glue_strictMonoOn g rs Prod.snd n hg hl ha,
    ?_, Glue.glue_forall g rs n hg ha P ?_⟩
  · intro i hi
    exact ⟨_,_,rC i hi,fun w hw => (Glue.glue_eqOn g rs n hg ha i hi hw).trans (er i hi w)⟩
  · intro i hi w hw
    rw [er i hi]
    exact hP i hi _ _ (rC i hi) w hw

/-! ## Certified normalized chart with physical calibration -/

structure ArcInput where
  c : ChartInput
  dm : ℚ
  dl : ℚ
  vl : ℚ
  vh : ℚ
  ql : ℚ
  qh : ℚ
  cutoff : ℕ
  leaves : List Calibration.ExteriorLeaf

def ArcInput.calibration (x : ArcInput) : Calibration.Input :=
  ⟨x.c.cm-x.dm-x.vh,x.c.cm+x.dm-x.vl,x.c.cm-x.dm+x.vl,x.c.cm+x.dm+x.vh,
    x.ql,x.qh,x.cutoff,x.leaves⟩

def ArcInput.betaModel (x : ArcInput) : J :=
  let bs := rootBoxes (x.c.cm-x.dm) (x.c.cm+x.dm) (x.c.cl-x.dl) (x.c.cl+x.dl) x.c.wa x.c.wb
  let gl := (fieldExpr 6).interval bs
  let kl := (fieldExpr 3).interval bs
  (-gl)/(box (x.c.cl-x.dl) (x.c.cl+x.dl) * kl)

def ArcInput.check (x : ArcInput) : Prop :=
  RootCheck x.c ∧ x.c.wb ≤ 13/10000 ∧ 14/100 ≤ x.c.cm-x.c.rm ∧ x.c.cm+x.c.rm ≤ 15/100 ∧
  0 < x.c.cl-x.c.rl ∧ chartRadiusM x.c (rootD x.c) ≤ x.dm ∧
  chartRadiusL x.c (rootD x.c) ≤ x.dl ∧ 0 ≤ x.vl ∧ 0 ≤ x.vh ∧
  x.vl^2 ≤ x.c.wa ∧ x.c.wb ≤ x.vh^2 ∧
  (x.betaModel-literal x.ql).pos = true ∧ (literal x.qh-x.betaModel).pos = true ∧
  x.calibration.check = true

instance (x : ArcInput) : Decidable x.check := by
  unfold ArcInput.check
  infer_instance

theorem ArcInput.point_sound (x : ArcInput) (h : x.check)
    (m l : ℝ → ℝ) (hr : RootChart x.c m l) :
    ∀ w ∈ Icc (x.c.wa : ℝ) (x.c.wb : ℝ), 0 < w →
      let a := m w-Real.sqrt w
      let b := m w+Real.sqrt w
      (0 < a ∧ a < b ∧ a+b < 1/2 ∧ a ≤ 151/1000 ∧ z (a,b) < 33/1000) ∧
      boundaryRoot (a,b) (l w) ∧ LocalArcSigns (a,b) (l w) ∧ ExteriorArcSigns (a,b) (l w) := by
  rcases h with ⟨hc,hwend,hmlo,hmhi,hllo,hdm,hdl,hvl,hvh,hvlo,hvhi,hβl,hβh,hcal⟩
  intro w hw hwpos
  obtain ⟨hm,hl,hf,hg,hmr,hlr,hLpos,_⟩ := hr.point w hw
  have hwa : (0 : ℝ) ≤ (x.c.wa : ℝ) := by exact_mod_cast hc.1.2.2.2.1
  have hwbig : w ∈ Icc (0 : ℝ) (13/10000) := by
    have h : (x.c.wb : ℝ) ≤ ((13/10000 : ℚ) : ℝ) := by exact_mod_cast hwend
    push_cast at h
    exact ⟨hwa.trans hw.1,hw.2.trans h⟩
  have hmwide : m w ∈ Icc (14/100 : ℝ) (15/100) := by
    have hlo : ((14/100 : ℚ) : ℝ) ≤ ((x.c.cm - x.c.rm : ℚ) : ℝ) := by exact_mod_cast hmlo
    have hhi : ((x.c.cm + x.c.rm : ℚ) : ℝ) ≤ ((15/100 : ℚ) : ℝ) := by exact_mod_cast hmhi
    push_cast at hlo hhi
    exact ⟨hlo.trans hm.1,hm.2.trans hhi⟩
  have hlpos : 0 < l w := by
    have hlo : (0:ℝ) < ((x.c.cl-x.c.rl : ℚ) : ℝ) := by exact_mod_cast hllo
    push_cast at hlo
    exact hlo.trans_le hl.1
  obtain ⟨hgeo,hbr⟩ := physical_root_geometry (m w) (l w) w hmwide hwbig hwpos hlpos hf hg
  have hms : m w ∈ Icc ((x.c.cm:ℝ)-x.dm) ((x.c.cm:ℝ)+x.dm) := by
    have hh : ((chartRadiusM x.c (rootD x.c):ℚ):ℝ) ≤ (x.dm : ℝ) := by exact_mod_cast hdm
    obtain ⟨ha,hb⟩ := abs_le.mp (hmr.trans hh)
    exact ⟨by linarith only [ha],by linarith only [hb]⟩
  have hls : l w ∈ Icc ((x.c.cl:ℝ)-x.dl) ((x.c.cl:ℝ)+x.dl) := by
    have hh : ((chartRadiusL x.c (rootD x.c):ℚ):ℝ) ≤ (x.dl : ℝ) := by exact_mod_cast hdl
    obtain ⟨ha,hb⟩ := abs_le.mp (hlr.trans hh)
    exact ⟨by linarith only [ha],by linarith only [hb]⟩
  have hsqrt : Real.sqrt w ∈ Icc (x.vl : ℝ) (x.vh : ℝ) := by
    apply sqrt_interval _ _ _ _ hw
    · exact_mod_cast hvl
    · exact_mod_cast hvh
    · exact_mod_cast hvlo
    · exact_mod_cast hvhi
  obtain ⟨ha,hb⟩ := physical_box_from_sqrt hms hsqrt
  have hmQ : m w ∈ Icc ((x.c.cm-x.dm:ℚ):ℝ) ((x.c.cm+x.dm:ℚ):ℝ) := by
    push_cast
    exact hms
  have hlQ : l w ∈ Icc ((x.c.cl-x.dl:ℚ):ℝ) ((x.c.cl+x.dl:ℚ):ℝ) := by
    push_cast
    exact hls
  have hGl := field_sound (x.c.cm-x.dm) (x.c.cm+x.dm) (x.c.cl-x.dl) (x.c.cl+x.dl)
    x.c.wa x.c.wb (m w) (l w) w hmQ hlQ hw (hwa.trans hw.1) 6
  have hKl := field_sound (x.c.cm-x.dm) (x.c.cm+x.dm) (x.c.cl-x.dl) (x.c.cl+x.dl)
    x.c.wa x.c.wb (m w) (l w) w hmQ hlQ hw (hwa.trans hw.1) 3
  have hexponent := box_sound (x.c.cl-x.dl) (x.c.cl+x.dl) (l w) hlQ
  have ht : |(0:ℝ)| ≤ 1 := by norm_num
  have hBE : Encl 0 x.betaModel (boundaryBeta (m w-Real.sqrt w,m w+Real.sqrt w) (l w)) := by
    rw [concrete_boundaryBeta]
    exact hGl.neg.div (hexponent.mul hKl ht) ht
  have hβ := And.intro (sub_pos.mp ((hBE.sub (literal_sound x.ql)).positive ht hβl)).le
    (sub_pos.mp (((literal_sound x.qh).sub hBE).positive ht hβh)).le
  have haQ : m w-Real.sqrt w ∈ Icc (x.calibration.al:ℝ) (x.calibration.ah:ℝ) := by
    unfold calibration
    push_cast
    exact ha
  have hbQ : m w+Real.sqrt w ∈ Icc (x.calibration.bl:ℝ) (x.calibration.bh:ℝ) := by
    unfold calibration
    push_cast
    exact hb
  have hβQ : boundaryBeta (m w-Real.sqrt w,m w+Real.sqrt w) (l w) ∈
      Icc (x.calibration.ql:ℝ) (x.calibration.qh:ℝ) := hβ
  have hk : 0 < deriv (fun z => kernel z (m w-Real.sqrt w,m w+Real.sqrt w)) (l w) := by
    rw [concrete_kernel_deriv]
    exact hLpos
  obtain ⟨hsupp,hext⟩ := x.calibration.sound hcal _ _ _ haQ hbQ hβQ hgeo.2.1.le hk
  exact ⟨hgeo,hbr,hsupp,hext⟩

theorem ArcInput.sound (x : ArcInput) (h : x.check) :
    ∃ m l, RootChart x.c m l ∧
      ∀ w ∈ Icc (x.c.wa : ℝ) (x.c.wb : ℝ), 0 < w →
      let a := m w-Real.sqrt w
      let b := m w+Real.sqrt w
      (0 < a ∧ a < b ∧ a+b < 1/2 ∧ a ≤ 151/1000 ∧ z (a,b) < 33/1000) ∧
      boundaryRoot (a,b) (l w) ∧ LocalArcSigns (a,b) (l w) ∧ ExteriorArcSigns (a,b) (l w) := by
  obtain ⟨m,l,hr⟩ := exists_rootChart x.c h.1
  exact ⟨m,l,hr,x.point_sound h m l hr⟩


/-! ## A checked covering family certifies the physical arc -/

theorem physical_arc_of_cover (n : ℕ) (g : ℕ → ℝ) (p : ℕ → ArcInput)
    (hg : MonotoneOn g (Iic (n+1)))
    (links : ∀ i ≤ n, ((p i).c.wa : ℝ) = g i ∧ ((p i).c.wb : ℝ) = g (i+1))
    (checks : ∀ i ≤ n, (p i).check)
    (adj : ∀ i < n, AdjacentCheck (p i).c (p (i+1)).c)
    (hg0 : g 0 = 0) (hgend : 0 < g (n+1))
    (s l0 t : ℝ) (hcrit : diagonalCritical s l0) (hst : s ≤ t)
    (hs : s ∈ Icc (((p 0).c.cm : ℝ)-(p 0).c.rm) (((p 0).c.cm : ℝ)+(p 0).c.rm))
    (hl0 : l0 ∈ Icc (((p 0).c.cl : ℝ)-(p 0).c.rl) (((p 0).c.cl : ℝ)+(p 0).c.rl))
    (hend : ∀ m l, RootChart (p n).c m l → t ≤ m (g (n+1))+Real.sqrt (g (n+1))) :
    ∃ A L, CertifiedArc s s t A L ∧ A s = s ∧ L s = l0 := by
  let P (w : ℝ) (r : ℝ × ℝ) : Prop :=
    0 < w →
      let a := r.1-Real.sqrt w
      let b := r.1+Real.sqrt w
      (0 < a ∧ a < b ∧ a+b < 1/2 ∧ a ≤ 151/1000 ∧ z (a,b) < 33/1000) ∧
      boundaryRoot (a,b) r.2 ∧ LocalArcSigns (a,b) r.2 ∧ ExteriorArcSigns (a,b) r.2
  have hp : ∀ i ≤ n, ∀ m l, RootChart (p i).c m l →
      ∀ w ∈ Icc (g i) (g (i+1)), P w (m w,l w) := by
    intro i hi m l hr w hw
    rw [← (links i hi).1, ← (links i hi).2] at hw
    exact (p i).point_sound (checks i hi) m l hr w hw
  obtain ⟨R,hcont,hm,hl,heq,hcb⟩ :=
    exists_diagonal_glue n g (fun i => (p i).c) hg links
      (fun i hi => (checks i hi).1) adj P hp
  have hedge {i : ℕ} (hi : i ≤ n) : g i ≤ g (i+1) :=
    hg (show i ∈ Iic (n+1) from by simpa using hi.trans (Nat.le_succ n))
      (show i+1 ∈ Iic (n+1) from by simpa using Nat.succ_le_succ hi) (Nat.le_succ i)
  have h0 : R 0 = (s,l0) := by
    obtain ⟨m,l,hchart,he⟩ := heq 0 (Nat.zero_le n)
    have hwg : 0 ∈ Icc (g 0) (g (0+1)) := by rw [hg0]; exact ⟨le_rfl,hg0 ▸ hedge (Nat.zero_le n)⟩
    have hw : (0:ℝ) ∈ Icc ((p 0).c.wa : ℝ) ((p 0).c.wb : ℝ) := by
      rwa [(links 0 (Nat.zero_le n)).1,(links 0 (Nat.zero_le n)).2]
    have hf0 : rootF s l0 0 = 0 := by
      rw [rootF_eq_kernel]
      simpa [kernel] using hcrit.2.2.1
    have hg0' : rootG s l0 0 = 0 := by
      rw [rootG_eq_gap]
      simpa [square] using hcrit.2.2.2
    obtain ⟨hm',hl'⟩ := (hchart.point 0 hw).2.2.2.2.2.2.2 s hs l0 hl0 hf0 hg0'
    rw [he hwg,hm',hl']
  have hEnd : t ≤ (R (g (n+1))).1+Real.sqrt (g (n+1)) := by
    obtain ⟨m,l,hchart,he⟩ := heq n le_rfl
    rw [he ⟨hedge le_rfl,le_rfl⟩]
    exact hend m l hchart
  rw [hg0] at hcont hm hl hcb
  exact Physical.physical_arc (fun w => (R w).1) (fun w => (R w).2) (g (n+1)) s l0 t
    hgend hcont.fst hcont.snd hm hl (congrArg Prod.fst h0) (congrArg Prod.snd h0) hst hEnd hcb



private def datum000 : ArcInput := {c:={cm:=14367439103494747/100000000000000000, cl:=3471116108365893/500000000000000, rm:=3/25600000, rl:=9/5120000, wa:=0, wb:=1/12800000, wc:=1/25600000, b00:=545389483401263779832233/1000000000000000000000000, b01:=398239565202277305251111/1000000000000000000000000, b10:=-7796973799237514325405259/1000000000000000000000000, b11:=-9834627703942513202331801/500000000000000000000000}, dm:=7038547313/100000000000000000, dl:=937504202431/1000000000000000000, vl:=0, vh:=69877124296868428013/250000000000000000000000, ql:=39453301353/200000000000, qh:=39455093457/200000000000, cutoff:=20, leaves:=[⟨35848703038071716571987/250000000000000000000000,5747/40000,20⟩]}

private def datum001 : ArcInput := {c:={cm:=14367453179460601/100000000000000000, cl:=1735558522820011/250000000000000, rm:=3/25600000, rl:=9/5120000, wa:=1/12800000, wb:=1/6400000, wc:=3/25600000, b00:=109077973119934578855027/200000000000000000000000, b01:=398240168806799790497421/1000000000000000000000000, b10:=-1949250313353691035355703/250000000000000000000000, b11:=-19669322458868255837526513/1000000000000000000000000}, dm:=4399091793/62500000000000000, dl:=468752501607/500000000000000000, vl:=279508497187473712051/1000000000000000000000000, vh:=790569415042094833/2000000000000000000000, ql:=49316573183/250000000000, qh:=197275253271/1000000000000, cutoff:=20, leaves:=[⟨286558353403232549167/2000000000000000000000,5747/40000,20⟩]}

private def datum002 : ArcInput := {c:={cm:=3591868573351941/25000000000000000, cl:=13884473806210849/2000000000000000, rm:=3/12800000, rl:=9/2560000, wa:=1/6400000, wb:=1/3200000, wc:=3/12800000, b00:=68173804862172149320953/125000000000000000000000, b01:=99560268554079864923649/250000000000000000000000, b10:=-1559408486970487037500861/200000000000000000000000, b11:=-4917355758971902301608043/250000000000000000000000}, dm:=140782207497/1000000000000000000, dl:=1875473354259/1000000000000000000, vl:=395284707521047416499/1000000000000000000000000, vh:=559016994374947424103/1000000000000000000000000, ql:=7890459641/40000000000, qh:=197279412907/1000000000000, cutoff:=20, leaves:=[⟨143115585157495195575897/1000000000000000000000000,5747/40000,20⟩]}

private def datum003 : ArcInput := {c:={cm:=1436751652129603/10000000000000000, cl:=216945078961471/31250000000000, rm:=3/6400000, rl:=9/1280000, wa:=1/3200000, wb:=1/1600000, wc:=3/6400000, b00:=272695792746565932836809/500000000000000000000000, b01:=99560721261301039204367/250000000000000000000000, b10:=-7797124798347766375251577/1000000000000000000000000, b11:=-4917406047971736490479589/250000000000000000000000}, dm:=140804747497/500000000000000000, dl:=3752800108579/1000000000000000000, vl:=279508497187473712051/500000000000000000000000, vh:=790569415042094833/1000000000000000000000, ql:=197251886397/1000000000000, qh:=12330483337/62500000000, cutoff:=20, leaves:=[⟨142884314188423211167/1000000000000000000000,5747/40000,20⟩]}

private def datum004 : ArcInput := {c:={cm:=7183800488524443/50000000000000000, cl:=1388450754826731/200000000000000, rm:=3/3200000, rl:=9/640000, wa:=1/1600000, wb:=1/800000, wc:=3/3200000, b00:=545393878685976422735351/1000000000000000000000000, b01:=199123253371181994415587/500000000000000000000000, b10:=-389864476390734743756371/50000000000000000000000, b11:=-19670026511727329531556551/1000000000000000000000000}, dm:=140849829097/250000000000000000, dl:=7513014221241/1000000000000000000, vl:=790569415042094832999/1000000000000000000000000, vh:=223606797749978969641/200000000000000000000000, ql:=39446534457/200000000000, qh:=197304379209/1000000000000, cutoff:=20, leaves:=[⟨28511482476484515430359/200000000000000000000000,5747/40000,20⟩]}

private def datum005 : ArcInput := {c:={cm:=1436771358467007/10000000000000000, cl:=3471134385356149/500000000000000, rm:=3/3200000, rl:=9/640000, wa:=1/800000, wb:=3/1600000, wc:=1/640000, b00:=545396936279220967470367/1000000000000000000000000, b01:=398251335753608192801811/1000000000000000000000000, b10:=-487344323265076522171887/62500000000000000000000, b11:=-3934112590889254587043203/200000000000000000000000}, dm:=563399040337/1000000000000000000, dl:=7513066049583/1000000000000000000, vl:=279508497187473712051/250000000000000000000000, vh:=1369306393762915283643/1000000000000000000000000, ql:=197230959471/1000000000000, qh:=197302667613/1000000000000, cutoff:=20, leaves:=[⟨142307266053897447716357/1000000000000000000000000,5747/40000,20⟩]}

private def datum006 : ArcInput := {c:={cm:=14367826192234937/100000000000000000, cl:=6942283767393639/1000000000000000, rm:=3/3200000, rl:=9/640000, wa:=3/1600000, wb:=1/400000, wc:=7/3200000, b00:=545399993875646033060169/1000000000000000000000000, b01:=398256164858223482863361/1000000000000000000000000, b10:=-1559545764507792787909003/200000000000000000000000, b11:=-19671099415754581450391763/1000000000000000000000000}, dm:=112679752879/200000000000000000, dl:=7513117881543/1000000000000000000, vl:=684653196881457641821/500000000000000000000000, vh:=790569415042094833/500000000000000000000, ql:=24653655831/125000000000, qh:=24662619501/125000000000, cutoff:=20, leaves:=[⟨71048279846750392667/500000000000000000000,5747/40000,20⟩]}

private def datum007 : ArcInput := {c:={cm:=1436793879974341/10000000000000000, cl:=6942298764177711/1000000000000000, rm:=3/3200000, rl:=9/640000, wa:=1/400000, wb:=1/320000, wc:=9/3200000, b00:=545403051475257908504873/1000000000000000000000000, b01:=24891312128513231331861/62500000000000000000000, b10:=-3898974239354301479020909/500000000000000000000000, b11:=-19671635895653188589745137/1000000000000000000000000}, dm:=281699244089/500000000000000000, dl:=469573106573/62500000000000000, vl:=1581138830084189665999/1000000000000000000000000, vh:=1767766952966368811003/1000000000000000000000000, ql:=39445506763/200000000000, qh:=98649622197/500000000000, cutoff:=20, leaves:=[⟨141911057645979553188997/1000000000000000000000000,5747/40000,20⟩]}

private def datum008 : ArcInput := {c:={cm:=7184025703597813/50000000000000000, cl:=6942313761064453/1000000000000000, rm:=3/3200000, rl:=9/640000, wa:=1/320000, wb:=3/800000, wc:=11/3200000, b00:=10908122181560867597897/20000000000000000000000, b01:=7965316466951540763651/20000000000000000000000, b10:=-7798168140749365925405689/1000000000000000000000000, b11:=-9836086197071315707703419/500000000000000000000000}, dm:=563398211899/1000000000000000000, dl:=375661076063/50000000000000000, vl:=883883476483184405501/500000000000000000000000, vh:=193649167310370844259/100000000000000000000000, ql:=197225820973/1000000000000, qh:=19729753277/100000000000, cutoff:=20, leaves:=[⟨14174345900064065255741/100000000000000000000000,5747/40000,20⟩]}

private def datum009 : ArcInput := {c:={cm:=3592055079567081/25000000000000000, cl:=6942336256587137/1000000000000000, rm:=3/1600000, rl:=9/320000, wa:=3/800000, wb:=1/200000, wc:=7/1600000, b00:=545410695488182832776147/1000000000000000000000000, b01:=199136533729855347733457/500000000000000000000000, b10:=-19496244112050411342569/2500000000000000000000, b11:=-9836488588368290679515117/500000000000000000000000}, dm:=281879452421/250000000000000000, dl:=15056105434029/1000000000000000000, vl:=1936491673103708442589/1000000000000000000000000, vh:=223606797749978969641/100000000000000000000000, ql:=49296842707/250000000000, qh:=197330846181/1000000000000, cutoff:=20, leaves:=[⟨14144500768737376630359/100000000000000000000000,5747/40000,20⟩]}

private def datum010 : ArcInput := {c:={cm:=1436844553283471/10000000000000000, cl:=3471183125488441/500000000000000, rm:=3/1600000, rl:=9/320000, wa:=1/200000, wb:=1/160000, wc:=9/1600000, b00:=136354202678206286534689/250000000000000000000000, b01:=4978534082534058411933/12500000000000000000000, b10:=-97486712551668278759393/12500000000000000000000, b11:=-19674050285270844115273429/1000000000000000000000000}, dm:=1127516726901/1000000000000000000, dl:=15056314624431/1000000000000000000, vl:=2236067977499789696409/1000000000000000000000000, vh:=2500000000000000000001/1000000000000000000000000, ql:=98591971933/500000000000, qh:=197327424097/1000000000000, cutoff:=20, leaves:=[⟨141183327811620198999999/1000000000000000000000000,5747/40000,20⟩]}

private def datum011 : ArcInput := {c:={cm:=7184335373587897/50000000000000000, cl:=1388479249155489/200000000000000, rm:=3/1600000, rl:=9/320000, wa:=1/160000, wb:=3/400000, wc:=11/1600000, b00:=8522233217971340879127/15625000000000000000000, b01:=398292386119285061885143/1000000000000000000000000, b10:=-1559875277387120935950197/200000000000000000000000, b11:=-19675123468182911033624591/1000000000000000000000000}, dm:=70469727781/62500000000000000, dl:=15056523840897/1000000000000000000, vl:=1/400, vh:=547722557505166113457/200000000000000000000000, ql:=98590258433/500000000000, qh:=24665500247/125000000000, cutoff:=20, leaves:=[⟨28189393433717522686543/200000000000000000000000,5747/40000,20⟩]}

private def datum012 : ArcInput := {c:={cm:=14368895961291597/100000000000000000, cl:=6942426240988817/1000000000000000, rm:=3/1600000, rl:=9/320000, wa:=3/400000, wb:=7/800000, wc:=13/1600000, b00:=545429041200195444192359/1000000000000000000000000, b01:=398302046009412034585407/1000000000000000000000000, b10:=-1949953948306913048815673/250000000000000000000000, b11:=-4919049181369753126017839/250000000000000000000000}, dm:=563757280961/500000000000000000, dl:=3764183261979/250000000000000000, vl:=684653196881457641821/250000000000000000000000, vh:=739509972887452005321/250000000000000000000000, ql:=197177089829/1000000000000, qh:=98660289909/500000000000, cutoff:=20, leaves:=[⟨35182448051701059994679/250000000000000000000000,5747/40000,20⟩]}

private def datum013 : ArcInput := {c:={cm:=287382423503641/2000000000000000, cl:=1388491247322209/200000000000000, rm:=3/1600000, rl:=9/320000, wa:=7/800000, wb:=1/100000, wc:=3/320000, b00:=872696250340654137263/1600000000000000000000, b01:=79662341254624201896633/200000000000000000000000, b10:=-7800255223011054564971833/1000000000000000000000000, b11:=-1229829378572837638359553/62500000000000000000000}, dm:=563756739713/500000000000000000, dl:=15056942262199/1000000000000000000, vl:=2958039891549808021283/1000000000000000000000000, vh:=3162277660168379331999/1000000000000000000000000, ql:=197173662753/1000000000000, qh:=197317157621/1000000000000, cutoff:=20, leaves:=[⟨140527806578172694668001/1000000000000000000000000,5747/40000,20⟩]}

private def datum014 : ArcInput := {c:={cm:=14369406211189187/100000000000000000, cl:=34712471002047107/5000000000000000, rm:=147/51200000, rl:=441/10240000, wa:=1/100000, wb:=61/5120000, wc:=561/51200000, b00:=272721448055221873481137/500000000000000000000000, b01:=79664786616004301311681/200000000000000000000000, b10:=-487550713125732107148517/62500000000000000000000, b11:=-4919657149811280507931007/250000000000000000000000}, dm:=1382142511/800000000000000, dl:=23104371821381/1000000000000000000, vl:=1581138830084189665999/500000000000000000000000, vh:=3451675317871018991941/1000000000000000000000000, ql:=98565584341/500000000000, qh:=7894039319/40000000000, cutoff:=20, leaves:=[⟨140240659115882101008059/1000000000000000000000000,5747/40000,20⟩]}

private def datum015 : ArcInput := {c:={cm:=287395021381711/2000000000000000, cl:=6942540132798421/1000000000000000, rm:=147/51200000, rl:=441/10240000, wa:=61/5120000, wb:=177/12800000, wc:=659/51200000, b00:=136363065038893467066117/250000000000000000000000, b01:=398338726806955513934261/1000000000000000000000000, b10:=-7801484377927178596190461/1000000000000000000000000, b11:=-9840136213384050527183601/500000000000000000000000}, dm:=863837827691/500000000000000000, dl:=11552433558843/500000000000000000, vl:=172583765893550949597/50000000000000000000000, vh:=929654673790219805831/250000000000000000000000, ql:=49281479709/250000000000, qh:=197345744581/1000000000000, cutoff:=20, leaves:=[⟨34994291080009809694169/250000000000000000000000,5747/40000,20⟩]}

private def datum016 : ArcInput := {c:={cm:=1796261990806719/12500000000000000, cl:=6942586066150693/1000000000000000, rm:=147/51200000, rl:=441/10240000, wa:=177/12800000, wb:=403/25600000, wc:=757/51200000, b00:=136365406057587810784753/250000000000000000000000, b01:=398353521410011813796841/1000000000000000000000000, b10:=-3901078700466159005214417/500000000000000000000000, b11:=-19681916428771177835391289/1000000000000000000000000}, dm:=863836585941/500000000000000000, dl:=11552681210061/500000000000000000, vl:=3718618695160879223323/1000000000000000000000000, vh:=1983821281012984798453/500000000000000000000000, ql:=197120668901/1000000000000, qh:=1973405061/10000000000, cutoff:=20, leaves:=[⟨69865794514669834201547/500000000000000000000000,5747/40000,20⟩]}

private def datum017 : ArcInput := {c:={cm:=718522039164677/5000000000000000, cl:=3471316000233193/500000000000000, rm:=147/51200000, rl:=441/10240000, wa:=403/25600000, wb:=113/6400000, wc:=171/10240000, b00:=272735494167381575614569/500000000000000000000000, b01:=199184158444625436369769/500000000000000000000000, b10:=-60959613117442845652171/7812500000000000000000, b11:=-9841780302638511688078257/500000000000000000000000}, dm:=1727670688429/1000000000000000000, dl:=23105857734883/1000000000000000000, vl:=793528512405193919381/200000000000000000000000, vh:=4201934078492902772731/1000000000000000000000000, ql:=98557709439/500000000000, qh:=19733526753/100000000000, cutoff:=20, leaves:=[⟨139500746083754068227269/1000000000000000000000000,5747/40000,20⟩]}

private def datum018 : ArcInput := {c:={cm:=14370785639605027/100000000000000000, cl:=3471338967872731/500000000000000, rm:=147/51200000, rl:=441/10240000, wa:=113/6400000, wb:=501/25600000, wc:=953/51200000, b00:=68185044058596219069153/125000000000000000000000, b01:=49797889155592884484131/125000000000000000000000, b10:=-3901751806115839140039947/500000000000000000000000, b11:=-4921301239076964703532567/250000000000000000000000}, dm:=863834102619/500000000000000000, dl:=23106353077521/1000000000000000000, vl:=420193407849290277273/100000000000000000000000, vh:=884766918459319431623/200000000000000000000000, ql:=39422033753/200000000000, qh:=24666253609/125000000000, cutoff:=20, leaves:=[⟨27856458827109686968377/200000000000000000000000,5747/40000,20⟩]}

private def datum019 : ArcInput := {c:={cm:=3592782623847051/25000000000000000, cl:=867840483998493/125000000000000, rm:=147/51200000, rl:=441/10240000, wa:=501/25600000, wb:=11/512000, wc:=1051/51200000, b00:=136372429158085132567041/250000000000000000000000, b01:=398397910476555784600371/1000000000000000000000000, b10:=-7804176800533434918219013/1000000000000000000000000, b11:=-19686849481886070201481809/1000000000000000000000000}, dm:=431916430477/250000000000000000, dl:=23106848425043/1000000000000000000, vl:=2211917296148298579057/500000000000000000000000, vh:=927024810886957868589/200000000000000000000000, ql:=49276229641/250000000000, qh:=98662395063/500000000000, cutoff:=20, leaves:=[⟨27814890646745068531411/200000000000000000000000,5747/40000,20⟩]}

private def datum020 : ArcInput := {c:={cm:=1437147535064309/10000000000000000, cl:=1735692452298461/250000000000000, rm:=147/51200000, rl:=441/10240000, wa:=11/512000, wb:=599/25600000, wc:=1149/51200000, b00:=136374770206360522381813/250000000000000000000000, b01:=2490079428654727335081/6250000000000000000000, b10:=-1560970008788375828956257/200000000000000000000000, b11:=-19688494182033983486368699/1000000000000000000000000}, dm:=863831619209/500000000000000000, dl:=2888417972117/125000000000000000, vl:=144847626701087166967/31250000000000000000000, vh:=2418596571361168534641/500000000000000000000000, ql:=98549834137/500000000000, qh:=49329887823/250000000000, cutoff:=20, leaves:=[⟨69437916350235072465359/500000000000000000000000,5747/40000,20⟩]}

private def datum021 : ArcInput := {c:={cm:=2245596907089/15625000000000, cl:=6942815747363221/1000000000000000, rm:=147/51200000, rl:=441/10240000, wa:=599/25600000, wb:=81/3200000, wc:=1247/51200000, b00:=54550844504805020551107/100000000000000000000000, b01:=49803438446176348726287/125000000000000000000000, b10:=-7805523342461631163998429/1000000000000000000000000, b11:=-19690139056774109841546877/1000000000000000000000000}, dm:=69106430199/40000000000000000, dl:=2310783914531/100000000000000000, vl:=4837193142722337069281/1000000000000000000000000, vh:=5031152949374526816921/1000000000000000000000000, ql:=39418883579/200000000000, qh:=19731431237/100000000000, cutoff:=20, leaves:=[⟨138685321443566498183079/1000000000000000000000000,5747/40000,20⟩]}

private def datum022 : ArcInput := {c:={cm:=2874433011913567/20000000000000000, cl:=1388572337299209/200000000000000, rm:=147/51200000, rl:=441/10240000, wa:=81/3200000, wb:=697/25600000, wc:=269/10240000, b00:=272758904650062718357463/500000000000000000000000, b01:=398442307430588681524299/1000000000000000000000000, b10:=-195154917402403408644887/25000000000000000000000, b11:=-19691784106128681785875359/1000000000000000000000000}, dm:=215957284009/125000000000000000, dl:=5777083637781/250000000000000000, vl:=125778823734363170423/25000000000000000000000, vh:=2608953933092725192437/500000000000000000000000, ql:=197089167427/1000000000000, qh:=2466363417/12500000000, cutoff:=20, leaves:=[⟨69251007535610413807563/500000000000000000000000,5747/40000,20⟩]}

private def datum023 : ArcInput := {c:={cm:=1796563739154701/12500000000000000, cl:=6942907626592429/1000000000000000, rm:=147/51200000, rl:=441/10240000, wa:=697/25600000, wb:=373/12800000, wc:=1443/51200000, b00:=272763586790825315826641/500000000000000000000000, b01:=49807138521044099284119/125000000000000000000000, b10:=-7806870104850588257173371/1000000000000000000000000, b11:=-15385491664156505116257/781250000000000000000}, dm:=1727655788563/1000000000000000000, dl:=23108829938831/1000000000000000000, vl:=5217907866185450384873/1000000000000000000000000, vh:=5398205720422296021707/1000000000000000000000000, ql:=19708391687/100000000000, qh:=98651917131/500000000000, cutoff:=20, leaves:=[⟨138325165756165220978293/1000000000000000000000000,5747/40000,21⟩]}

private def datum024 : ArcInput := {c:={cm:=14372854766379137/100000000000000000, cl:=1735738391913071/250000000000000, rm:=147/51200000, rl:=441/10240000, wa:=373/12800000, wb:=159/5120000, wc:=1541/51200000, b00:=545536537892577494772559/1000000000000000000000000, b01:=19923595489138790008933/50000000000000000000000, b10:=-3903771784363867271334377/500000000000000000000000, b11:=-492376868219278302787867/25000000000000000000000}, dm:=1727653305013/1000000000000000000, dl:=11554662668583/500000000000000000, vl:=2699102860211148010853/500000000000000000000000, vh:=1393168320322422490879/250000000000000000000000, ql:=12317416639/62500000000, qh:=49324648769/250000000000, cutoff:=20, leaves:=[⟨34538536682299166759121/250000000000000000000000,5747/40000,21⟩]}

private def datum025 : ArcInput := {c:={cm:=3593299904748079/25000000000000000, cl:=1735749877418921/250000000000000, rm:=147/51200000, rl:=441/10240000, wa:=159/5120000, wb:=211/6400000, wc:=1639/51200000, b00:=136386475558220573747641/250000000000000000000000, b01:=199243356136961060032971/500000000000000000000000, b10:=-976027135966532563435191/125000000000000000000000, b11:=-19696720302103611612388987/1000000000000000000000000}, dm:=431912705381/250000000000000000, dl:=23109820752743/1000000000000000000, vl:=1114534656257937992703/200000000000000000000000, vh:=2870921019463962892249/500000000000000000000000, ql:=19707341549/100000000000, qh:=197293355801/1000000000000, cutoff:=20, leaves:=[⟨68994213250086855107751/500000000000000000000000,5747/40000,21⟩]}

private def datum026 : ArcInput := {c:={cm:=898346529442323/6250000000000000, cl:=3471522726331317/500000000000000, rm:=147/51200000, rl:=441/10240000, wa:=211/6400000, wb:=893/25600000, wc:=1737/51200000, b00:=545555266602532507999831/1000000000000000000000000, b01:=398501515641860407122157/1000000000000000000000000, b10:=-97611133273351708670257/12500000000000000000000, b11:=-19698366050140149499611443/1000000000000000000000000}, dm:=1727648338391/1000000000000000000, dl:=11555158099691/500000000000000000, vl:=5741842038927925784497/1000000000000000000000000, vh:=5906167327463725015523/1000000000000000000000000, ql:=98534082333/500000000000, qh:=197288116439/1000000000000, cutoff:=20, leaves:=[⟨137827549734969563984477/1000000000000000000000000,5747/40000,21⟩]}

private def datum027 : ArcInput := {c:={cm:=7186944661316813/50000000000000000, cl:=6943091396613191/1000000000000000, rm:=147/51200000, rl:=441/10240000, wa:=893/25600000, wb:=471/12800000, wc:=367/10240000, b00:=545564631001500800233349/1000000000000000000000000, b01:=398516319886655489404349/1000000000000000000000000, b10:=-7809564291139779559476453/1000000000000000000000000, b11:=-9850005986451596005937657/500000000000000000000000}, dm:=431911463717/250000000000000000, dl:=5777702908649/250000000000000000, vl:=2953083663731862507761/500000000000000000000000, vh:=3033021389637732178979/500000000000000000000000, ql:=98531456877/500000000000, qh:=197282876989/1000000000000, cutoff:=20, leaves:=[⟨68835561400602963821021/500000000000000000000000,5747/40000,21⟩]}

private def datum028 : ArcInput := {c:={cm:=359360164974441/2500000000000000, cl:=1735790078586447/250000000000000, rm:=147/25600000, rl:=441/5120000, wa:=471/12800000, wb:=13/320000, wc:=991/25600000, b00:=272789338827426728406397/500000000000000000000000, b01:=398538527898106302096639/1000000000000000000000000, b10:=-7810574838435466435187289/1000000000000000000000000, b11:=-19702481184708955441887637/1000000000000000000000000}, dm:=865515981833/250000000000000000, dl:=23250178509153/500000000000000000, vl:=6066042779275464357957/1000000000000000000000000, vh:=199180449749718157423/31250000000000000000000, ql:=19694482071/100000000000, qh:=197385234157/1000000000000, cutoff:=20, leaves:=[⟨4292713422933065217577/31250000000000000000000,5747/40000,21⟩]}

private def datum029 : ArcInput := {c:={cm:=359377407473011/2500000000000000, cl:=1735813052007159/250000000000000, rm:=147/25600000, rl:=441/5120000, wa:=13/320000, wb:=569/12800000, wc:=1089/25600000, b00:=272798703314149552445079/500000000000000000000000, b01:=199284070824837209950667/500000000000000000000000, b10:=-390596121392100362887127/50000000000000000000000, b11:=-788230963154732487513879/40000000000000000000000}, dm:=3462054627331/1000000000000000000, dl:=46502393558167/1000000000000000000, vl:=1274754878398196207507/200000000000000000000000, vh:=6667317676547293482803/1000000000000000000000000, ql:=49233576707/250000000000, qh:=49343691563/250000000000, cutoff:=20, leaves:=[⟨137080183258029775517197/1000000000000000000000000,5747/40000,21⟩]}

private def datum030 : ArcInput := {c:={cm:=14375785996749801/100000000000000000, cl:=6943344105566179/1000000000000000, rm:=147/25600000, rl:=441/5120000, wa:=569/12800000, wb:=309/6400000, wc:=1187/25600000, b00:=13640403392961077061553/25000000000000000000000, b01:=199298879454945099207951/500000000000000000000000, b10:=-1953317559466057618517473/250000000000000000000000, b11:=-9854533836168433826911943/500000000000000000000000}, dm:=1731022663611/500000000000000000, dl:=11626107550629/250000000000000000, vl:=3333658838273646741401/500000000000000000000000, vh:=694847105484364812001/100000000000000000000000, ql:=19692379259/100000000000, qh:=49341074499/250000000000, cutoff:=20, leaves:=[⟨13680592686732713987999/100000000000000000000000,5747/40000,21⟩]}

private def datum031 : ArcInput := {c:={cm:=2875295138493133/20000000000000000, cl:=6943436006958609/1000000000000000, rm:=147/25600000, rl:=441/5120000, wa:=309/6400000, wb:=667/12800000, wc:=257/5120000, b00:=136408716231258966849439/250000000000000000000000, b01:=79725475935858019764831/200000000000000000000000, b10:=-7814618268534937817457243/1000000000000000000000000, b11:=-19712361965293935156979449/1000000000000000000000000}, dm:=3462036027359/1000000000000000000, dl:=46506466963603/1000000000000000000, vl:=6948471054843648120009/1000000000000000000000000, vh:=7218682358990454983739/1000000000000000000000000, ql:=98456638997/500000000000, qh:=19735382939/100000000000, cutoff:=20, leaves:=[⟨136542612529638836016261/1000000000000000000000000,5747/40000,21⟩]}

private def datum032 : ArcInput := {c:={cm:=2875433077213601/20000000000000000, cl:=867940989025761/125000000000000, rm:=147/25600000, rl:=441/5120000, wa:=667/12800000, wb:=179/3200000, wc:=1383/25600000, b00:=27282679712391449330973/50000000000000000000000, b01:=79731400791682952918623/200000000000000000000000, b10:=-7815966519886946295826793/1000000000000000000000000, b11:=-246445711973987092949541/12500000000000000000000}, dm:=1731013363711/500000000000000000, dl:=290678148949/6250000000000000, vl:=3609341179495227491869/500000000000000000000000, vh:=3739568825412897785727/500000000000000000000000, ql:=196902763041/1000000000000, qh:=12333960027/62500000000, cutoff:=20, leaves:=[⟨68144527091563416214273/500000000000000000000000,5747/40000,21⟩]}

private def datum033 : ArcInput := {c:={cm:=898615942347299/6250000000000000, cl:=694361982130879/100000000000000, rm:=147/25600000, rl:=441/5120000, wa:=179/3200000, wb:=153/2560000, wc:=1481/25600000, b00:=136418080921643234106653/250000000000000000000000, b01:=49835828968475385268773/125000000000000000000000, b10:=-7817314991953038623222689/1000000000000000000000000, b11:=-4929738162597855705019007/250000000000000000000000}, dm:=3462017427389/1000000000000000000, dl:=23255270402841/500000000000000000, vl:=7479137650825795571453/1000000000000000000000000, vh:=1932705762008278382729/250000000000000000000000, ql:=196892247731/1000000000000, qh:=1578663129/8000000000, cutoff:=20, leaves:=[⟨34011066427526834367271/250000000000000000000000,5747/40000,21⟩]}

private def datum034 : ArcInput := {c:={cm:=14378544766931983/100000000000000000, cl:=6943711734266883/1000000000000000, rm:=147/25600000, rl:=441/5120000, wa:=153/2560000, wb:=407/6400000, wc:=1579/25600000, b00:=272845526620508001664843/500000000000000000000000, b01:=79743252609598757530099/200000000000000000000000, b10:=-3909331842382924644990971/500000000000000000000000, b11:=-19722249042890762831536437/1000000000000000000000000}, dm:=865502031949/250000000000000000, dl:=23256288954607/500000000000000000, vl:=1546164609606622706183/200000000000000000000000, vh:=7974568953868290428729/1000000000000000000000000, ql:=196881732063/1000000000000, qh:=197322421467/1000000000000, cutoff:=20, leaves:=[⟨135807416707323743571271/1000000000000000000000000,5747/40000,21⟩]}

private def datum035 : ArcInput := {c:={cm:=2875846890838733/20000000000000000, cl:=867975456385061/125000000000000, rm:=147/25600000, rl:=441/5120000, wa:=407/6400000, wb:=863/12800000, wc:=1677/25600000, b00:=13642744572772538152173/25000000000000000000000, b01:=398745897859529104177603/1000000000000000000000000, b10:=-3910006299178800805713109/500000000000000000000000, b11:=-2465693266949555645836799/125000000000000000000000}, dm:=3461998827723/1000000000000000000, dl:=11628653774847/250000000000000000, vl:=996821119233536303591/125000000000000000000000, vh:=8211082449957496316457/1000000000000000000000000, ql:=196871216039/1000000000000, qh:=98655975729/500000000000, cutoff:=20, leaves:=[⟨135577800093151430683543/1000000000000000000000000,5747/40000,21⟩]}

private def datum036 : ArcInput := {c:={cm:=14379924139341677/100000000000000000, cl:=6943895571749841/1000000000000000, rm:=147/25600000, rl:=441/5120000, wa:=863/12800000, wb:=57/800000, wc:=71/1024000, b00:=545728512695987653282559/1000000000000000000000000, b01:=99693884045736105777209/250000000000000000000000, b10:=-7821361732761730124582187/1000000000000000000000000, b11:=-19728843928688209434170167/1000000000000000000000000}, dm:=1730994763943/500000000000000000, dl:=23258326203589/500000000000000000, vl:=1026385306244687039557/125000000000000000000000, vh:=8440971508067066091559/1000000000000000000000000, ql:=196860699657/1000000000000, qh:=197301481099/1000000000000, cutoff:=20, leaves:=[⟨135354807895821817908441/1000000000000000000000000,5747/40000,21⟩]}

private def datum037 : ArcInput := {c:={cm:=359515345559401/2500000000000000, cl:=1735996874068771/250000000000000, rm:=147/25600000, rl:=441/5120000, wa:=57/800000, wb:=961/12800000, wc:=1873/25600000, b00:=136436810649005189662427/250000000000000000000000, b01:=398805178018781120304777/1000000000000000000000000, b10:=-1955677772002679019114243/250000000000000000000000, b11:=-9866071211172838506618511/500000000000000000000000}, dm:=3461980228083/1000000000000000000, dl:=5814836228201/125000000000000000, vl:=4220485754033533045779/500000000000000000000000, vh:=4332381706405842536793/500000000000000000000000, ql:=98425091459/500000000000, qh:=197291010389/1000000000000, cutoff:=20, leaves:=[⟨67568956415360315963207/500000000000000000000000,5747/40000,21⟩]}

private def datum038 : ArcInput := {c:={cm:=7190651751648347/50000000000000000, cl:=17360198561641/2500000000000, rm:=147/25600000, rl:=441/5120000, wa:=961/12800000, wb:=101/1280000, wc:=1971/25600000, b00:=27288298630537661421829/50000000000000000000000, b01:=99708705841894639251713/250000000000000000000000, b10:=-7824060664137525771711081/1000000000000000000000000, b11:=-19735441616748627358747081/1000000000000000000000000}, dm:=1730985464099/500000000000000000, dl:=11630181837627/250000000000000000, vl:=1732952682562337014717/200000000000000000000000, vh:=8882919002219934685607/1000000000000000000000000, ql:=196839665821/1000000000000, qh:=3082508427/15625000000, cutoff:=20, leaves:=[⟨134926654059818807314393/1000000000000000000000000,5747/40000,21⟩]}

private def datum039 : ArcInput := {c:={cm:=14381993182103697/100000000000000000, cl:=3472085678446959/500000000000000, rm:=147/25600000, rl:=441/5120000, wa:=101/1280000, wb:=1059/12800000, wc:=2069/25600000, b00:=109156940547985409546137/200000000000000000000000, b01:=398864472229877941503533/1000000000000000000000000, b10:=-7825410461174343829513181/1000000000000000000000000, b11:=-3947748302415338182305131/200000000000000000000000}, dm:=3461961628459/1000000000000000000, dl:=11630691248007/250000000000000000, vl:=4441459501109967342803/500000000000000000000000, vh:=454792191555659847171/50000000000000000000000, ql:=12301821773/62500000000, qh:=197270067917/1000000000000, cutoff:=20, leaves:=[⟨6736031301414765702829/50000000000000000000000,5747/40000,21⟩]}

private def datum040 : ArcInput := {c:={cm:=1797835357349619/12500000000000000, cl:=6944263292987843/1000000000000000, rm:=147/25600000, rl:=441/5120000, wa:=1059/12800000, wb:=277/3200000, wc:=2167/25600000, b00:=109160686596659280933391/200000000000000000000000, b01:=398894124606217109651673/1000000000000000000000000, b10:=-1565352095830863210963909/200000000000000000000000, b11:=-19742042108509773578254233/1000000000000000000000000}, dm:=692390465759/200000000000000000, dl:=46524802743841/1000000000000000000, vl:=9095843831113196943419/1000000000000000000000000, vh:=4651948516482098816049/500000000000000000000000, ql:=196818630557/1000000000000, qh:=39451919231/200000000000, cutoff:=20, leaves:=[⟨67259734801338263683951/500000000000000000000000,5747/40000,21⟩]}

private def datum041 : ArcInput := {c:={cm:=3595843133344101/25000000000000000, cl:=6944355232938353/1000000000000000, rm:=147/25600000, rl:=441/5120000, wa:=277/3200000, wb:=1157/12800000, wc:=453/5120000, b00:=109164432668122723711881/200000000000000000000000, b01:=199461890248568200640991/500000000000000000000000, b10:=-1565622143622083839206333/200000000000000000000000, b11:=-19745343406227831363222131/1000000000000000000000000}, dm:=1730971514441/500000000000000000, dl:=46526840594073/1000000000000000000, vl:=9303897032964197632097/1000000000000000000000000, vh:=380295937396128385199/40000000000000000000000, ql:=196808112389/1000000000000, qh:=197249124043/1000000000000, cutoff:=20, leaves:=[⟨5372914598233277934801/40000000000000000000000,5747/40000,21⟩]}

private def datum042 : ArcInput := {c:={cm:=3596015551460533/25000000000000000, cl:=6944447176745567/1000000000000000, rm:=147/25600000, rl:=441/5120000, wa:=1157/12800000, wb:=603/6400000, wc:=2363/25600000, b00:=545840893811618631193137/1000000000000000000000000, b01:=398953439903177701486637/1000000000000000000000000, b10:=-391473058903735441520803/50000000000000000000000, b11:=-394972908108212456842963/20000000000000000000000}, dm:=3461933729311/1000000000000000000, dl:=46528878571261/1000000000000000000, vl:=4753699217451604814987/500000000000000000000000, vh:=9706634329158588428009/1000000000000000000000000, ql:=24599699233/125000000000, qh:=9861932579/50000000000, cutoff:=20, leaves:=[⟨134130525795533420571991/1000000000000000000000000,5747/40000,21⟩]}

private def datum043 : ArcInput := {c:={cm:=3596187969048497/25000000000000000, cl:=1388907824881943/200000000000000, rm:=147/25600000, rl:=441/5120000, wa:=603/6400000, wb:=251/2560000, wc:=2461/25600000, b00:=136464906099017350020163/250000000000000000000000, b01:=199491551412438997253199/500000000000000000000000, b10:=-7830811859080653403585641/1000000000000000000000000, b11:=-19751948106238288779649281/1000000000000000000000000}, dm:=108185138419/31250000000000000, dl:=363522786241/7812500000000000, vl:=1213329291144823553501/125000000000000000000000, vh:=9901862198596787177973/1000000000000000000000000, ql:=196787074981/1000000000000, qh:=197228178767/1000000000000, cutoff:=20, leaves:=[⟨133942194638913684822027/1000000000000000000000000,5747/40000,21⟩]}

private def datum044 : ArcInput := {c:={cm:=3596360386108003/25000000000000000, cl:=6944631075930929/1000000000000000, rm:=147/25600000, rl:=441/5120000, wa:=251/2560000, wb:=163/1600000, wc:=2559/25600000, b00:=136469588773427564241887/250000000000000000000000, b01:=3990127692627798857443/10000000000000000000000, b10:=-3916081380580319278938413/500000000000000000000000, b11:=-1975525150889080498301119/100000000000000000000000}, dm:=3461915129873/1000000000000000000, dl:=23266477417119/500000000000000000, vl:=2475465549649196794493/250000000000000000000000, vh:=5046657309546587392497/500000000000000000000000, ql:=196776555741/1000000000000, qh:=197217705603/1000000000000, cutoff:=20, leaves:=[⟨66878819455048536107503/500000000000000000000000,5747/40000,21⟩]}

private def datum045 : ArcInput := {c:={cm:=719306560527809/5000000000000000, cl:=6944723031309379/1000000000000000, rm:=147/25600000, rl:=441/5120000, wa:=163/1600000, wb:=1353/12800000, wc:=2657/25600000, b00:=68237135738036113897271/125000000000000000000000, b01:=199521219608711563840469/500000000000000000000000, b10:=-3916756942173678443211171/500000000000000000000000, b11:=-19758555613548234724760611/1000000000000000000000000}, dm:=3461905830209/1000000000000000000, dl:=46534993133743/1000000000000000000, vl:=10093314619093174784993/1000000000000000000000000, vh:=2056240501497818469619/200000000000000000000000, ql:=12297877259/62500000000, qh:=24650904011/125000000000, cutoff:=20, leaves:=[⟨26715329538448499730381/200000000000000000000000,5747/40000,21⟩]}

private def datum046 : ArcInput := {c:={cm:=1438682087456649/10000000000000000, cl:=3472407495272609/500000000000000, rm:=147/25600000, rl:=441/5120000, wa:=1353/12800000, wb:=701/6400000, wc:=551/5120000, b00:=6823947710344409154409/12500000000000000000000, b01:=99768028172337370129301/250000000000000000000000, b10:=-3917432614336726100015259/500000000000000000000000, b11:=-19761860420390717968321757/1000000000000000000000000}, dm:=3461896530641/1000000000000000000, dl:=11634257886039/250000000000000000, vl:=5140601253744546174047/500000000000000000000000, vh:=5232858922233619705059/500000000000000000000000, ql:=19675551619/100000000000, qh:=197196758223/1000000000000, cutoff:=20, leaves:=[⟨66699514502333509794941/500000000000000000000000,138537014502333509794941/1000000000000000000000000,21⟩, ⟨138537014502333509794941/1000000000000000000000000,5747/40000,21⟩]}

private def datum047 : ArcInput := {c:={cm:=575500421458511/4000000000000000, cl:=6944906953638683/1000000000000000, rm:=147/25600000, rl:=441/5120000, wa:=701/6400000, wb:=1451/12800000, wc:=2853/25600000, b00:=136483636965815345097807/250000000000000000000000, b01:=19955089483954821030083/50000000000000000000000, b10:=-783621679417255213104311/100000000000000000000000, b11:=-9882582964799329622727229/500000000000000000000000}, dm:=3461887231107/1000000000000000000, dl:=290869187909/6250000000000000, vl:=10465717844467239410117/1000000000000000000000000, vh:=2661758993128416200111/250000000000000000000000, ql:=98372497939/500000000000, qh:=197186284007/1000000000000, cutoff:=20, leaves:=[⟨33306151876220744549889/250000000000000000000000,69224901876220744549889/500000000000000000000000,21⟩, ⟨69224901876220744549889/500000000000000000000000,5747/40000,21⟩]}

private def datum048 : ArcInput := {c:={cm:=7194100098122609/50000000000000000, cl:=6944998920589847/1000000000000000, rm:=147/25600000, rl:=441/5120000, wa:=1451/12800000, wb:=3/25600, wc:=2951/25600000, b00:=272976639505572344339431/500000000000000000000000, b01:=79826294037441509808049/200000000000000000000000, b10:=-7837568580876007225499521/1000000000000000000000000, b11:=-19768472141351945296278427/1000000000000000000000000}, dm:=1730938965701/500000000000000000, dl:=9308221738107/200000000000000000, vl:=10647035972513664800443/1000000000000000000000000, vh:=10825317547305483084547/1000000000000000000000000, ql:=196734475209/1000000000000, qh:=1232348809/6250000000, cutoff:=20, leaves:=[⟨133053222537215294915453/1000000000000000000000000,138364113031461440665653/1000000000000000000000000,21⟩, ⟨138364113031461440665653/1000000000000000000000000,5747/40000,20⟩]}

private def datum049 : ArcInput := {c:={cm:=1438888985391359/10000000000000000, cl:=2778036356559587/400000000000000, rm:=147/25600000, rl:=441/5120000, wa:=3/25600, wb:=1549/12800000, wc:=3049/25600000, b00:=545972010270969474008277/1000000000000000000000000, b01:=24947572138388839173241/62500000000000000000000, b10:=-3919460294408985777389181/500000000000000000000000, b11:=-19771779055831265131966787/1000000000000000000000000}, dm:=1730934315847/500000000000000000, dl:=46543147423073/1000000000000000000, vl:=5412658773652741542273/500000000000000000000000, vh:=11000710204345899412073/1000000000000000000000000, ql:=98361977091/500000000000, qh:=197165334523/1000000000000, cutoff:=20, leaves:=[⟨132884726466158306587927/1000000000000000000000000,138279864996009480194101/1000000000000000000000000,21⟩, ⟨138279864996009480194101/1000000000000000000000000,5747/40000,20⟩]}

private def datum050 : ArcInput := {c:={cm:=14389579509468003/100000000000000000, cl:=138903657321323/20000000000000, rm:=147/25600000, rl:=441/5120000, wa:=1549/12800000, wb:=799/6400000, wc:=3147/25600000, b00:=34124421352654474009219/62500000000000000000000, b01:=399190841760680791851141/1000000000000000000000000, b10:=-7840272818030271964768041/1000000000000000000000000, b11:=-1977508667321673573531313/100000000000000000000000}, dm:=3461859332119/1000000000000000000, dl:=46545186273889/1000000000000000000, vl:=1375088775543237426509/125000000000000000000000, vh:=698334374377704537753/62500000000000000000000, ql:=196713432799/1000000000000, qh:=39430971851/200000000000, cutoff:=20, leaves:=[⟨8294936452831539899747/62500000000000000000000,27639398677131797033021/200000000000000000000000,21⟩, ⟨27639398677131797033021/200000000000000000000000,5747/40000,20⟩]}

private def datum051 : ArcInput := {c:={cm:=3597567290727089/25000000000000000, cl:=6945274844591601/1000000000000000, rm:=147/25600000, rl:=441/5120000, wa:=799/6400000, wb:=1647/12800000, wc:=649/5120000, b00:=273004736562702291744947/500000000000000000000000, b01:=199610266413562268912611/500000000000000000000000, b10:=-7841625268546108685200567/1000000000000000000000000, b11:=-1977839499368886594057751/100000000000000000000000}, dm:=3461850032553/1000000000000000000, dl:=46547225230047/1000000000000000000, vl:=11173349990043272604047/1000000000000000000000000, vh:=2268672519338126068447/200000000000000000000000, ql:=98351455529/500000000000, qh:=49286095909/250000000000, cutoff:=20, leaves:=[⟨26511173436472075331553/200000000000000000000000,13811543535426330111167/100000000000000000000000,21⟩, ⟨13811543535426330111167/100000000000000000000000,5747/40000,20⟩]}

private def datum052 : ArcInput := {c:={cm:=14390958814234633/100000000000000000, cl:=3472683413487739/500000000000000, rm:=147/25600000, rl:=441/5120000, wa:=1647/12800000, wb:=53/400000, wc:=3343/25600000, b00:=8531690698742452239731/15625000000000000000000, b01:=399250227414095218989141/1000000000000000000000000, b10:=-7842977940398256862839181/1000000000000000000000000, b11:=-247271300217852001405301/12500000000000000000000}, dm:=3461840732993/1000000000000000000, dl:=46549264297229/1000000000000000000, vl:=5671681298345315171117/500000000000000000000000, vh:=460434577328853528839/40000000000000000000000, ql:=196692388959/1000000000000, qh:=197133907667/1000000000000, cutoff:=20, leaves:=[⟨5295810474735679951161/40000000000000000000000,69017566348677802144941/500000000000000000000000,21⟩, ⟨69017566348677802144941/500000000000000000000000,5747/40000,20⟩]}

private def datum053 : ArcInput := {c:={cm:=1798956057930853/12500000000000000, cl:=868182351652243/125000000000000, rm:=147/25600000, rl:=441/5120000, wa:=53/400000, wb:=349/2560000, wc:=3441/25600000, b00:=136511734106138625548107/250000000000000000000000, b01:=399279925522133677422433/1000000000000000000000000, b10:=-1568866166723867848400917/200000000000000000000000, b11:=-19785013744615093554966783/1000000000000000000000000}, dm:=432728929187/125000000000000000, dl:=46551303476431/1000000000000000000, vl:=5755432216610669110487/500000000000000000000000, vh:=2335192711533675543559/200000000000000000000000, ql:=24585233313/125000000000, qh:=197123431347/1000000000000, cutoff:=20, leaves:=[⟨26447411849073273256441/200000000000000000000000,68978015692959631356257/500000000000000000000000,21⟩, ⟨68978015692959631356257/500000000000000000000000,5747/40000,20⟩]}

private def datum054 : ArcInput := {c:={cm:=14392338110544883/100000000000000000, cl:=3472775401659589/500000000000000, rm:=147/25600000, rl:=441/5120000, wa:=349/2560000, wb:=897/6400000, wc:=3539/25600000, b00:=546065668240266275742899/1000000000000000000000000, b01:=399309627151780430987899/1000000000000000000000000, b10:=-7845683948242227422360029/1000000000000000000000000, b11:=-9894162087715131123151293/500000000000000000000000}, dm:=3461822134099/1000000000000000000, dl:=46553342771393/1000000000000000000, vl:=5837981778834188858897/500000000000000000000000, vh:=11838760492551574548051/1000000000000000000000000, ql:=196671343691/1000000000000, qh:=197112954677/1000000000000, cutoff:=20, leaves:=[⟨132081158790763156451949/1000000000000000000000000,137878081158694221976581/1000000000000000000000000,21⟩, ⟨137878081158694221976581/1000000000000000000000000,5747/40000,20⟩]}

private def datum055 : ArcInput := {c:={cm:=14393027755528803/100000000000000000, cl:=868205349659917/125000000000000, rm:=147/25600000, rl:=441/5120000, wa:=897/6400000, wb:=1843/12800000, wc:=3637/25600000, b00:=546084400166399009630531/1000000000000000000000000, b01:=7986786646071556882359/20000000000000000000000, b10:=-7847037284299605725011293/1000000000000000000000000, b11:=-19791635310054293687432481/1000000000000000000000000}, dm:=3461812834587/1000000000000000000, dl:=46555382169169/1000000000000000000, vl:=236775209851031490961/20000000000000000000000, vh:=11999348940671739628549/1000000000000000000000000, ql:=4916520513/25000000000, qh:=24637809707/125000000000, cutoff:=20, leaves:=[⟨131927466801781703371451/1000000000000000000000000,137801235164279934766927/1000000000000000000000000,21⟩, ⟨137801235164279934766927/1000000000000000000000000,5747/40000,20⟩]}

private def datum056 : ArcInput := {c:={cm:=287874347967971/2000000000000000, cl:=217054212346831/31250000000000, rm:=147/25600000, rl:=441/5120000, wa:=1843/12800000, wb:=473/3200000, wc:=747/5120000, b00:=546103132202700348804063/1000000000000000000000000, b01:=399369040978066684372051/1000000000000000000000000, b10:=-7848390841824262590965813/1000000000000000000000000, b11:=-1237184196791741666316249/62500000000000000000000}, dm:=1730901767513/500000000000000000, dl:=11639355418703/250000000000000000, vl:=2999837235167934907137/250000000000000000000000, vh:=6078908207893914234277/500000000000000000000000, ql:=196650296993/1000000000000, qh:=49273000071/250000000000, cutoff:=20, leaves:=[⟨65887947882331322765723/500000000000000000000000,137725449645796781175231/1000000000000000000000000,21⟩, ⟨137725449645796781175231/1000000000000000000000000,5747/40000,20⟩]}

private def datum057 : ArcInput := {c:={cm:=7197203519577043/50000000000000000, cl:=1736456699194279/250000000000000, rm:=147/25600000, rl:=441/5120000, wa:=473/3200000, wb:=1941/12800000, wc:=3833/25600000, b00:=109224372869783922185071/200000000000000000000000, b01:=399398753175789094190933/1000000000000000000000000, b10:=-7849744620849095930122091/1000000000000000000000000, b11:=-19798259691451772302852547/1000000000000000000000000}, dm:=21636213973/6250000000000000, dl:=9311892259587/200000000000000000, vl:=12157816415787828468553/1000000000000000000000000, vh:=12314244800230341368557/1000000000000000000000000, ql:=49159943277/250000000000, qh:=197081522561/1000000000000, cutoff:=20, leaves:=[⟨131626363797074838631443/1000000000000000000000000,137650683662079368593437/1000000000000000000000000,21⟩, ⟨137650683662079368593437/1000000000000000000000000,5747/40000,20⟩]}

private def datum058 : ArcInput := {c:={cm:=719754833889769/5000000000000000, cl:=6945918802315081/1000000000000000, rm:=147/25600000, rl:=441/5120000, wa:=1941/12800000, wb:=199/1280000, wc:=3931/25600000, b00:=273070298302401945536841/500000000000000000000000, b01:=399428468897285987450591/1000000000000000000000000, b10:=-3925549310703436456646657/500000000000000000000000, b11:=-1237598308661674314623589/62500000000000000000000}, dm:=865446234077/250000000000000000, dl:=46561501030397/1000000000000000000, vl:=3078561200057585342139/250000000000000000000000, vh:=3117177709884375520571/250000000000000000000000, ql:=39325849773/200000000000, qh:=24633880561/125000000000, cutoff:=20, leaves:=[⟨32869698538369997479429/250000000000000000000000,8598556177522402649/62500000000000000000,21⟩, ⟨8598556177522402649/62500000000000000000,5747/40000,20⟩]}

private def datum059 : ArcInput := {c:={cm:=1439578631432239/10000000000000000, cl:=3473005405856331/500000000000000, rm:=147/25600000, rl:=441/5120000, wa:=199/1280000, wb:=2039/12800000, wc:=4029/25600000, b00:=273079664485050946260881/500000000000000000000000, b01:=399458188143098909031323/1000000000000000000000000, b10:=-3926226421765239153998161/500000000000000000000000, b11:=-2475610861281724409085699/125000000000000000000000}, dm:=3461775636777/1000000000000000000, dl:=46563540864203/1000000000000000000, vl:=12468710839537502082283/1000000000000000000000000, vh:=12621286582595294195169/1000000000000000000000000, ql:=98309362133/500000000000, qh:=12316285379/62500000000, cutoff:=20, leaves:=[⟨131333114784991828804831/1000000000000000000000000,68752029578095433845567/500000000000000000000000,21⟩, ⟨68752029578095433845567/500000000000000000000000,5747/40000,20⟩]}

private def datum060 : ArcInput := {c:={cm:=2879295189747021/20000000000000000, cl:=6946102824970019/1000000000000000, rm:=147/25600000, rl:=441/5120000, wa:=2039/12800000, wb:=261/1600000, wc:=4127/25600000, b00:=546178061444559690070411/1000000000000000000000000, b01:=99871977728442533710613/250000000000000000000000, b10:=-7853807287252602568764717/1000000000000000000000000, b11:=-2476025193329209572090719/125000000000000000000000}, dm:=1730883168723/500000000000000000, dl:=46565580819981/1000000000000000000, vl:=394415205706102943599/31250000000000000000000, vh:=63860198872224004373/5000000000000000000000, ql:=49152049827/250000000000, qh:=19705008729/100000000000, cutoff:=20, leaves:=[⟨655946289732844015627/5000000000000000000000,137432130737055959559013/1000000000000000000000000,21⟩, ⟨137432130737055959559013/1000000000000000000000000,5747/40000,20⟩]}

private def datum061 : ArcInput := {c:={cm:=7198755198194913/50000000000000000, cl:=868280106511687/125000000000000, rm:=147/12800000, rl:=441/2560000, wa:=261/1600000, wb:=1093/6400000, wc:=2137/12800000, b00:=546206160360367345329621/1000000000000000000000000, b01:=199766250840036156470389/500000000000000000000000, b10:=-1571167873680936844505851/200000000000000000000000, b11:=-9906587426467999311908661/500000000000000000000000}, dm:=3475355487751/500000000000000000, dl:=23563427848803/250000000000000000, vl:=12772039774444800874599/1000000000000000000000000, vh:=6534165019342563252219/500000000000000000000000, ql:=39274103671/200000000000, qh:=98628130659/500000000000, cutoff:=20, leaves:=[⟨65449911607118815747781/500000000000000000000000,137287418664160853622499/1000000000000000000000000,21⟩, ⟨137287418664160853622499/1000000000000000000000000,5747/40000,20⟩]}

private def datum062 : ArcInput := {c:={cm:=35997224131323/250000000000000, cl:=6946424901768903/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=1093/6400000, wb:=571/3200000, wc:=447/2560000, b00:=273121812980570228092013/500000000000000000000000, b01:=399591968377205445092601/1000000000000000000000000, b10:=-7858549585841447049407341/1000000000000000000000000, b11:=-19819808396190190820521469/1000000000000000000000000}, dm:=3475339434771/500000000000000000, dl:=94262312969489/1000000000000000000, vl:=13068330038685126504437/1000000000000000000000000, vh:=6679025003696273032841/500000000000000000000000, ql:=6135919363/31250000000, qh:=39447069669/200000000000, cutoff:=20, leaves:=[⟨65311947919514955967159/500000000000000000000000,137149454977169504459843/1000000000000000000000000,21⟩, ⟨137149454977169504459843/1000000000000000000000000,5747/40000,20⟩]}

private def datum063 : ArcInput := {c:={cm:=1440026890021079/10000000000000000, cl:=3473304483443249/500000000000000, rm:=147/12800000, rl:=441/2560000, wa:=571/3200000, wb:=1191/6400000, wc:=2333/12800000, b00:=546281091994008411965033/1000000000000000000000000, b01:=79930289836705483983109/200000000000000000000000, b10:=-1965315172565818802739021/250000000000000000000000, b11:=-3965288952311021061612063/200000000000000000000000}, dm:=6950646764603/1000000000000000000, dl:=94270915614943/1000000000000000000, vl:=13358050007392546065681/1000000000000000000000000, vh:=13641618305758301783259/1000000000000000000000000, ql:=196328319433/1000000000000, qh:=3081475531/15625000000, cutoff:=20, leaves:=[⟨130354120049584995216741/1000000000000000000000000,13701456708305990631101/100000000000000000000000,21⟩, ⟨13701456708305990631101/100000000000000000000000,5747/40000,20⟩]}

private def datum064 : ArcInput := {c:={cm:=7200824069717261/50000000000000000, cl:=1389358609489511/200000000000000, rm:=147/12800000, rl:=441/2560000, wa:=1191/6400000, wb:=31/160000, wc:=2431/12800000, b00:=273159279228466853416693/500000000000000000000000, b01:=199855472051690521388437/500000000000000000000000, b10:=-7863972681931681715350627/1000000000000000000000000, b11:=-4958270987620099129960931/250000000000000000000000}, dm:=6950614661379/1000000000000000000, dl:=47139759680321/500000000000000000, vl:=6820809152879150891629/500000000000000000000000, vh:=13919410907075054805299/1000000000000000000000000, ql:=98153608903/500000000000, qh:=197193518233/1000000000000, cutoff:=20, leaves:=[⟨130090119872608786194701/1000000000000000000000000,27376513399036913590949/200000000000000000000000,21⟩, ⟨27376513399036913590949/200000000000000000000000,5747/40000,20⟩]}

private def datum065 : ArcInput := {c:={cm:=7201513685100029/50000000000000000, cl:=217093035732921/31250000000000, rm:=147/12800000, rl:=441/2560000, wa:=31/160000, wb:=1289/6400000, wc:=2529/12800000, b00:=273178012673949883539323/500000000000000000000000, b01:=399770453141106083417757/1000000000000000000000000, b10:=-7866685561109937320933719/1000000000000000000000000, b11:=-3967945192883404335673783/200000000000000000000000}, dm:=1390116511891/200000000000000000, dl:=94288124196347/1000000000000000000, vl:=6959705453537527402649/500000000000000000000000, vh:=14191766979484971800169/1000000000000000000000000, ql:=12267882171/62500000000, qh:=98586300547/500000000000, cutoff:=20, leaves:=[⟨129831556139956153199831/1000000000000000000000000,34188321282367810159921/250000000000000000000000,21⟩, ⟨34188321282367810159921/250000000000000000000000,5747/40000,20⟩]}

private def datum066 : ArcInput := {c:={cm:=900275412031697/6250000000000000, cl:=6947161254905619/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=1289/6400000, wb:=669/3200000, wc:=2627/12800000, b00:=546393492664876895846731/1000000000000000000000000, b01:=399829976301041902654453/1000000000000000000000000, b10:=-1573879865612106164615181/200000000000000000000000, b11:=-2480796350602065099787377/125000000000000000000000}, dm:=434409403669/62500000000000000, dl:=47148365053343/500000000000000000, vl:=1773970872435621475021/125000000000000000000000, vh:=578359749636850161053/40000000000000000000000, ql:=196265010223/1000000000000, qh:=39430336513/200000000000, cutoff:=20, leaves:=[⟨5183124865347662478947/40000000000000000000000,136626567876952153429219/1000000000000000000000000,21⟩, ⟨136626567876952153429219/1000000000000000000000000,5747/40000,20⟩]}

private def datum067 : ArcInput := {c:={cm:=14405785806355667/100000000000000000, cl:=3473672690902643/500000000000000, rm:=147/12800000, rl:=441/2560000, wa:=669/3200000, wb:=1387/6400000, wc:=109/512000, b00:=546430960405831502976023/1000000000000000000000000, b01:=39988951358753784891597/100000000000000000000000, b10:=-1574422796609133077451851/200000000000000000000000, b11:=-2481627309141421995353403/125000000000000000000000}, dm:=6950518359493/1000000000000000000, dl:=47152668555659/500000000000000000, vl:=3614748435230313506581/250000000000000000000000, vh:=7360685260218643528847/500000000000000000000000, ql:=98121952133/500000000000, qh:=98565381323/500000000000, cutoff:=20, leaves:=[⟨64664768512379944971153/500000000000000000000000,17062784446637429788133/125000000000000000000000,21⟩, ⟨17062784446637429788133/125000000000000000000000,5747/40000,20⟩]}

private def datum068 : ArcInput := {c:={cm:=14407165011745277/100000000000000000, cl:=1736882381038469/250000000000000, rm:=147/12800000, rl:=441/2560000, wa:=1387/6400000, wb:=359/1600000, wc:=2823/12800000, b00:=273234214284369337666111/500000000000000000000000, b01:=199974532502467987584743/500000000000000000000000, b10:=-7874829526328478299181301/1000000000000000000000000, b11:=-1985966897081503825909569/100000000000000000000000}, dm:=6950486261607/1000000000000000000, dl:=47156972601537/500000000000000000, vl:=14721370520437287057693/1000000000000000000000000, vh:=117024626398009705417/7812500000000000000000, ql:=98111398433/500000000000, qh:=98554920669/500000000000, cutoff:=20, leaves:=[⟨2016961678941342511041/15625000000000000000000,34095070196863957386711/250000000000000000000000,21⟩, ⟨34095070196863957386711/250000000000000000000000,5747/40000,20⟩]}

private def datum069 : ArcInput := {c:={cm:=1440854420867577/10000000000000000, cl:=6947713681952731/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=359/1600000, wb:=297/1280000, wc:=2921/12800000, b00:=273252948575781992345549/500000000000000000000000, b01:=400008630557583501897983/1000000000000000000000000, b10:=-1969386489542873165274871/250000000000000000000000, b11:=-2483290287415213212090841/125000000000000000000000}, dm:=6950454165349/1000000000000000000, dl:=94322554399851/1000000000000000000, vl:=119833217431561938347/8000000000000000000000, vh:=15232572008692425675863/1000000000000000000000000, ql:=98100844011/500000000000, qh:=197088918641/1000000000000, cutoff:=20, leaves:=[⟨128845919623899925324137/1000000000000000000000000,34065116718474122311097/250000000000000000000000,21⟩, ⟨34065116718474122311097/250000000000000000000000,5747/40000,20⟩]}

private def datum070 : ArcInput := {c:={cm:=1801240424643371/12500000000000000, cl:=694789785520317/100000000000000, rm:=147/12800000, rl:=441/2560000, wa:=297/1280000, wb:=767/3200000, wc:=3019/12800000, b00:=109308673230454041482237/200000000000000000000000, b01:=400068210249831346572093/1000000000000000000000000, b10:=-123129113731830235455661/15625000000000000000000, b11:=-9936489230053226021183761/500000000000000000000000}, dm:=173760551753/25000000000000000, dl:=47165582332551/500000000000000000, vl:=7616286004346212837931/500000000000000000000000, vh:=1548184420539103603597/100000000000000000000000, ql:=98090288867/500000000000, qh:=39413598911/200000000000, cutoff:=20, leaves:=[⟨12861043934400852396403/100000000000000000000000,136142726734564128152051/1000000000000000000000000,21⟩, ⟨136142726734564128152051/1000000000000000000000000,5747/40000,20⟩]}

private def datum071 : ArcInput := {c:={cm:=900706411072409/6250000000000000, cl:=6948082043906583/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=767/3200000, wb:=1583/6400000, wc:=3117/12800000, b00:=273290417784415530449769/500000000000000000000000, b01:=16005112163441166865521/40000000000000000000000, b10:=-7882981488588828316364143/1000000000000000000000000, b11:=-4969909363656365435320611/250000000000000000000000}, dm:=347519498819/50000000000000000, dl:=18867955206599/200000000000000000, vl:=15481844205391036035969/1000000000000000000000000, vh:=15727165987551603379943/1000000000000000000000000, ql:=196159466003/1000000000000, qh:=197047069079/1000000000000, cutoff:=20, leaves:=[⟨128378909394057456620057/1000000000000000000000000,34006740440050571653027/250000000000000000000000,22⟩, ⟨34006740440050571653027/250000000000000000000000,5747/40000,20⟩]}

private def datum072 : ArcInput := {c:={cm:=450396304647197/3125000000000000, cl:=868533281008039/125000000000000, rm:=147/12800000, rl:=441/2560000, wa:=1583/6400000, wb:=51/200000, wc:=643/2560000, b00:=109323661079840749962703/200000000000000000000000, b01:=200093706035263536902751/500000000000000000000000, b10:=-1577140117537789918112189/200000000000000000000000, b11:=-19886299284335441701031243/1000000000000000000000000}, dm:=3475178942059/500000000000000000, dl:=11793548561243/125000000000000000, vl:=7863582993775801689971/500000000000000000000000, vh:=15968719422671311999071/1000000000000000000000000, ql:=196138352827/1000000000000, qh:=98513071107/500000000000, cutoff:=20, leaves:=[⟨128151147706547610000929/1000000000000000000000000,6795654045853058645283/50000000000000000000000,22⟩, ⟨6795654045853058645283/50000000000000000000000,5747/40000,20⟩]}

private def datum073 : ArcInput := {c:={cm:=14414060911801943/100000000000000000, cl:=6948450467677731/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=51/200000, wb:=1681/6400000, wc:=3313/12800000, b00:=273327887820679163426523/500000000000000000000000, b01:=10006175855191985394477/25000000000000000000000, b10:=-3944210288200458471902689/500000000000000000000000, b11:=-77706890432399745090629/3906250000000000000000}, dm:=6950325793121/1000000000000000000, dl:=47178501017177/500000000000000000, vl:=1596871942267131199907/100000000000000000000000, vh:=3241334601672588815299/200000000000000000000000, ql:=3064331847/15625000000, qh:=197005213959/1000000000000, cutoff:=20, leaves:=[⟨25585397156772672984701/200000000000000000000000,135800999956333191513251/1000000000000000000000000,22⟩, ⟨135800999956333191513251/1000000000000000000000000,5747/40000,20⟩]}

private def datum074 : ArcInput := {c:={cm:=14415440066433363/100000000000000000, cl:=3474317351374063/500000000000000, rm:=147/12800000, rl:=441/2560000, wa:=1681/6400000, wb:=173/640000, wc:=3411/12800000, b00:=273346623146621608167577/500000000000000000000000, b01:=400306670501843435723731/1000000000000000000000000, b10:=-1972785363746671286060153/250000000000000000000000, b11:=-19899631455160528443394157/1000000000000000000000000}, dm:=6950293703541/1000000000000000000, dl:=11795702084193/125000000000000000, vl:=8103336504181472038247/500000000000000000000000, vh:=8220591523728690899977/500000000000000000000000, ql:=39219224429/200000000000, qh:=98492142157/500000000000, cutoff:=21, leaves:=[⟨63853133661586353600023/500000000000000000000000,13569064072660169196047/100000000000000000000000,22⟩, ⟨13569064072660169196047/100000000000000000000000,5747/40000,20⟩]}

private def datum075 : ArcInput := {c:={cm:=7208409606302063/50000000000000000, cl:=3474409476638471/500000000000000, rm:=147/12800000, rl:=441/2560000, wa:=173/640000, wb:=1779/6400000, wc:=3509/12800000, b00:=546730717352834660367329/1000000000000000000000000, b01:=400366320957372314282761/1000000000000000000000000, b10:=-7893863223710491928874823/1000000000000000000000000, b11:=-19906301799193860485298673/1000000000000000000000000}, dm:=1737565403781/250000000000000000, dl:=94374232393551/1000000000000000000, vl:=16441183047457381799953/1000000000000000000000000, vh:=16672394848971157928729/1000000000000000000000000, ql:=98037502319/500000000000, qh:=615510479/3125000000, cutoff:=21, leaves:=[⟨127488847015454978071271/1000000000000000000000000,135581930573357193720581/1000000000000000000000000,22⟩, ⟨135581930573357193720581/1000000000000000000000000,5747/40000,20⟩]}

private def datum076 : ArcInput := {c:={cm:=14418198350314193/100000000000000000, cl:=3474501609632717/500000000000000, rm:=147/12800000, rl:=441/2560000, wa:=1779/6400000, wb:=457/1600000, wc:=3607/12800000, b00:=546768188818073612174987/1000000000000000000000000, b01:=25026624098664253131277/62500000000000000000000, b10:=-3948292941417003410022401/500000000000000000000000, b11:=-19912974984254395779415823/1000000000000000000000000}, dm:=347511476413/50000000000000000, dl:=18876569843099/200000000000000000, vl:=2084049356121394741091/125000000000000000000000, vh:=8450221890577785295273/500000000000000000000000, ql:=196053885687/1000000000000, qh:=196942420857/1000000000000, cutoff:=21, leaves:=[⟨63637294746229049704727/500000000000000000000000,33868700453118207137607/250000000000000000000000,22⟩, ⟨33868700453118207137607/250000000000000000000000,5747/40000,20⟩]}

private def datum077 : ArcInput := {c:={cm:=1802447184945391/12500000000000000, cl:=3474593750357523/500000000000000, rm:=147/12800000, rl:=441/2560000, wa:=457/1600000, wb:=1877/6400000, wc:=741/2560000, b00:=546805660686932999731231/1000000000000000000000000, b01:=400485664369966903431211/1000000000000000000000000, b10:=-3949654716310758414313579/500000000000000000000000, b11:=-19919651011803719404164919/1000000000000000000000000}, dm:=6950197442333/1000000000000000000, dl:=9439146710933/100000000000000000, vl:=3380088756231114118109/200000000000000000000000, vh:=8562728099151578221857/500000000000000000000000, ql:=49008191323/250000000000, qh:=196921487043/1000000000000, cutoff:=21, leaves:=[⟨63531684199942895278143/500000000000000000000000,135369191266801104192321/1000000000000000000000000,22⟩, ⟨135369191266801104192321/1000000000000000000000000,5747/40000,20⟩]}

private def datum078 : ArcInput := {c:={cm:=14420956600350807/100000000000000000, cl:=6949371797627071/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=1877/6400000, wb:=963/3200000, wc:=3803/12800000, b00:=546843132957358368716287/1000000000000000000000000, b01:=400545357335752904598747/1000000000000000000000000, b10:=-7902033873335338503213313/1000000000000000000000000, b11:=-9963164941651903091525737/500000000000000000000000}, dm:=3475082679017/500000000000000000, dl:=94400086108217/1000000000000000000, vl:=17125456198303156443713/1000000000000000000000000, vh:=4336887564832641588781/250000000000000000000000, ql:=196011643453/1000000000000, qh:=1230628449/6250000000, cutoff:=21, leaves:=[⟨31713766394704867411219/250000000000000000000000,33816259964220616569357/250000000000000000000000,22⟩, ⟨33816259964220616569357/250000000000000000000000,5747/40000,20⟩]}

private def datum079 : ArcInput := {c:={cm:=7211167856338467/50000000000000000, cl:=1389911222000577/200000000000000, rm:=147/12800000, rl:=441/2560000, wa:=963/3200000, wb:=79/256000, wc:=3901/12800000, b00:=13672015140682698923721/25000000000000000000000, b01:=400605064480348205063051/1000000000000000000000000, b10:=-3952379602619462428234897/500000000000000000000000, b11:=-19933011600217777350300671/1000000000000000000000000}, dm:=6950133275209/1000000000000000000, dl:=1180108827561/12500000000000000, vl:=17347550259330566355123/1000000000000000000000000, vh:=17566836653193995018159/1000000000000000000000000, ql:=19599052017/100000000000, qh:=12304975953/62500000000, cutoff:=21, leaves:=[⟨126649570340300135981841/1000000000000000000000000,135162292238237583689831/1000000000000000000000000,22⟩, ⟨135162292238237583689831/1000000000000000000000000,5747/40000,20⟩]}

private def datum080 : ArcInput := {c:={cm:=7211857408270647/50000000000000000, cl:=3474870218921913/500000000000000, rm:=147/12800000, rl:=441/2560000, wa:=79/256000, wb:=253/800000, wc:=3999/12800000, b00:=546918078694731409356787/1000000000000000000000000, b01:=1001661964520294528113/2500000000000000000000, b10:=-7907485428595221778129557/1000000000000000000000000, b11:=-19939696164009493693507131/1000000000000000000000000}, dm:=3475050596761/500000000000000000, dl:=94417327384833/1000000000000000000, vl:=8783418326596997509079/500000000000000000000000, vh:=17783419243778739638647/1000000000000000000000000, ql:=97984697721/500000000000, qh:=39371735453/200000000000, cutoff:=21, leaves:=[⟨126446778820440678361353/1000000000000000000000000,27012179295784513826057/200000000000000000000000,22⟩, ⟨27012179295784513826057/200000000000000000000000,5747/40000,20⟩]}

private def datum081 : ArcInput := {c:={cm:=450784184748239/3125000000000000, cl:=3474962390575621/500000000000000, rm:=147/12800000, rl:=441/2560000, wa:=253/800000, wb:=2073/6400000, wc:=4097/12800000, b00:=109391110431515830874087/200000000000000000000000, b01:=100181130330857033363483/250000000000000000000000, b10:=-7910212543667381183072289/1000000000000000000000000, b11:=-19946383576143745029401401/1000000000000000000000000}, dm:=6950069113193/1000000000000000000, dl:=18885189932123/200000000000000000, vl:=8891709621889369819323/500000000000000000000000, vh:=17997395644925962453747/1000000000000000000000000, ql:=19594826927/100000000000, qh:=196837737893/1000000000000, cutoff:=21, leaves:=[⟨126246593405397324546253/1000000000000000000000000,134960803772015597891173/1000000000000000000000000,22⟩, ⟨134960803772015597891173/1000000000000000000000000,5747/40000,20⟩]}

private def datum082 : ArcInput := {c:={cm:=1442647299888367/10000000000000000, cl:=6950109139926523/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=2073/6400000, wb:=1061/3200000, wc:=839/2560000, b00:=273496513006903638951777/500000000000000000000000, b01:=200392135515322695855341/500000000000000000000000, b10:=-7912940550719146581053279/1000000000000000000000000, b11:=-155883389360049507559683/7812500000000000000000}, dm:=6950037034033/1000000000000000000, dl:=94434573018861/1000000000000000000, vl:=8998697822462981226873/500000000000000000000000, vh:=9104428867315071730183/500000000000000000000000, ql:=97963570827/500000000000, qh:=196816797131/1000000000000, cutoff:=21, leaves:=[⟨63024461108586261769817/500000000000000000000000,134861968178518181513519/1000000000000000000000000,22⟩, ⟨134861968178518181513519/1000000000000000000000000,5747/40000,20⟩]}

private def datum083 : ArcInput := {c:={cm:=14427852077361167/100000000000000000, cl:=6950293514170989/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=1061/3200000, wb:=2171/6400000, wc:=4293/12800000, b00:=136757625065340150775613/250000000000000000000000, b01:=400844034934141265136963/1000000000000000000000000, b10:=-3957834725006756614244393/500000000000000000000000, b11:=-1247485434456487165945227/62500000000000000000000}, dm:=6950004956333/1000000000000000000, dl:=18888639495771/200000000000000000, vl:=3641771546926028692073/200000000000000000000000, vh:=9208946058045947746391/500000000000000000000000, ql:=195906012593/1000000000000, qh:=196795854979/1000000000000, cutoff:=21, leaves:=[⟨62926839326281720753609/500000000000000000000000,134764346396828760162837/1000000000000000000000000,22⟩, ⟨134764346396828760162837/1000000000000000000000000,5747/40000,20⟩]}

private def datum084 : ArcInput := {c:={cm:=7214615573687931/50000000000000000, cl:=6950477903886013/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=2171/6400000, wb:=111/320000, wc:=4391/12800000, b00:=54706797489818632183107/100000000000000000000000, b01:=1252824415744638845521/3125000000000000000000, b10:=-395919962090693757648157/50000000000000000000000, b11:=-19966462917263545144228381/1000000000000000000000000}, dm:=3474986440057/500000000000000000, dl:=47225911519561/500000000000000000, vl:=18417892116091895492781/1000000000000000000000000, vh:=3724916106437834929833/200000000000000000000000, ql:=24485610261/125000000000, qh:=196774911437/1000000000000, cutoff:=21, leaves:=[⟨25132156193737866270167/200000000000000000000000,67333948777753548751379/500000000000000000000000,22⟩, ⟨67333948777753548751379/500000000000000000000000,5747/40000,20⟩]}

private def datum085 : ArcInput := {c:={cm:=721530510446377/5000000000000000, cl:=6950662309072923/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=111/320000, wb:=2269/6400000, wc:=4489/12800000, b00:=547105449922228526920339/1000000000000000000000000, b01:=3207708842779598136149/8000000000000000000000, b10:=-247535310199483267687109/31250000000000000000000, b11:=-9986580868716965151048141/500000000000000000000000}, dm:=3474970402479/500000000000000000, dl:=18892089936099/200000000000000000, vl:=4656145133047293662291/250000000000000000000000, vh:=9414500119496520565117/500000000000000000000000, ql:=195863750139/1000000000000, qh:=98376983253/500000000000, cutoff:=21, leaves:=[⟨62735075954738700434883/500000000000000000000000,1682157287831455002559/12500000000000000000000,22⟩, ⟨1682157287831455002559/12500000000000000000000,5747/40000,20⟩]}

private def datum086 : ArcInput := {c:={cm:=7215994631007963/50000000000000000, cl:=3475423364866543/500000000000000, rm:=147/12800000, rl:=441/2560000, wa:=2269/6400000, wb:=1159/3200000, wc:=4587/12800000, b00:=34196432833214517212521/62500000000000000000000, b01:=401023411866010183493869/1000000000000000000000000, b10:=-1584772300797158327018757/200000000000000000000000, b11:=-998993170664208942769547/50000000000000000000000}, dm:=694990873107/100000000000000000, dl:=94469077415177/1000000000000000000, vl:=18829000238993041130233/1000000000000000000000000, vh:=2378903042896031944121/125000000000000000000000, ql:=39168523349/200000000000, qh:=24591627523/125000000000, cutoff:=21, leaves:=[⟨15660214796032491805879/125000000000000000000000,134478366256522924094371/1000000000000000000000000,22⟩, ⟨134478366256522924094371/1000000000000000000000000,5747/40000,20⟩]}

private def datum087 : ArcInput := {c:={cm:=7216684153320381/50000000000000000, cl:=1737757791466963/250000000000000, rm:=147/12800000, rl:=441/2560000, wa:=1159/3200000, wb:=2367/6400000, wc:=937/2560000, b00:=273590200561870876015627/500000000000000000000000, b01:=200541616299171233856191/500000000000000000000000, b10:=-1981648493721102135870387/250000000000000000000000, b11:=-624580248321389111964893/31250000000000000000000}, dm:=3474938329323/500000000000000000, dl:=94477706252007/1000000000000000000, vl:=19031224343168255552967/1000000000000000000000000, vh:=2403915263429640940887/125000000000000000000000, ql:=97910740953/500000000000, qh:=196712072473/1000000000000, cutoff:=21, leaves:=[⟨15636926385288980809113/125000000000000000000000,2687704252283286712377/20000000000000000000000,22⟩, ⟨2687704252283286712377/20000000000000000000000,5747/40000,20⟩]}

private def datum088 : ArcInput := {c:={cm:=902171708925111/6250000000000000, cl:=695121561747859/100000000000000, rm:=147/12800000, rl:=441/2560000, wa:=2367/6400000, wb:=151/400000, wc:=4783/12800000, b00:=273608938648548864817629/500000000000000000000000, b01:=200571533774410914242653/500000000000000000000000, b10:=-1982331834835704332782587/250000000000000000000000, b11:=-19993275337905704795993133/1000000000000000000000000}, dm:=3474922293699/500000000000000000, dl:=47243168086359/500000000000000000, vl:=3846264421487425505419/200000000000000000000000, vh:=19429359227725447559571/1000000000000000000000000, ql:=97900172811/500000000000, qh:=196691123371/1000000000000, cutoff:=21, leaves:=[⟨124911164355704914440429/1000000000000000000000000,26858617850295292599247/200000000000000000000000,22⟩, ⟨26858617850295292599247/200000000000000000000000,5747/40000,20⟩]}

private def datum089 : ArcInput := {c:={cm:=721806318524937/5000000000000000, cl:=6951400084566631/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=151/400000, wb:=493/1280000, wc:=4881/12800000, b00:=547255353849439782530813/1000000000000000000000000, b01:=401202916721829714553139/1000000000000000000000000, b10:=-793206159762449723950673/100000000000000000000000, b11:=-9999992794809927659627871/500000000000000000000000}, dm:=6949812517571/1000000000000000000, dl:=23623741799283/250000000000000000, vl:=1942935922772544755957/100000000000000000000000, vh:=1226587380320904818007/62500000000000000000000, ql:=97889603947/500000000000, qh:=196670172879/1000000000000, cutoff:=21, leaves:=[⟨7795557237958459494493/62500000000000000000000,33550491244476848154943/250000000000000000000000,22⟩, ⟨33550491244476848154943/250000000000000000000000,5747/40000,20⟩]}

private def datum090 : ArcInput := {c:={cm:=90234408685821/625000000000000, cl:=6951584567133349/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=493/1280000, wb:=1257/3200000, wc:=4979/12800000, b00:=547292830778708698041381/1000000000000000000000000, b01:=80252556024349048808551/200000000000000000000000, b10:=-7934796749993230258703173/1000000000000000000000000, b11:=-20006698702899709810439671/1000000000000000000000000}, dm:=6949780448861/1000000000000000000, dl:=18900719862063/200000000000000000, vl:=19625398085134477088111/1000000000000000000000000, vh:=19819497975478591824039/1000000000000000000000000, ql:=97879034361/500000000000, qh:=98324610499/500000000000, cutoff:=21, leaves:=[⟨124548606141386147175961/1000000000000000000000000,134111810145548648854739/1000000000000000000000000,22⟩, ⟨134111810145548648854739/1000000000000000000000000,5747/40000,20⟩]}

private def datum091 : ArcInput := {c:={cm:=7219442200249719/50000000000000000, cl:=13903538130360129/2000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=1257/3200000, wb:=2563/6400000, wc:=5077/12800000, b00:=109466061616567470528379/200000000000000000000000, b01:=10033066443823814055463/25000000000000000000000, b10:=-3968766398356151652158261/500000000000000000000000, b11:=-1250838417451179236002771/62500000000000000000000}, dm:=3474874190847/500000000000000000, dl:=18902446505733/200000000000000000, vl:=9909748987739295912019/500000000000000000000000, vh:=800468612751305820993/40000000000000000000000, ql:=24467116013/125000000000, qh:=98314133863/500000000000, cutoff:=21, leaves:=[⟨4974807157513201619007/40000000000000000000000,13402259654438651208071/100000000000000000000000,22⟩, ⟨13402259654438651208071/100000000000000000000000,5747/40000,20⟩]}

private def datum092 : ArcInput := {c:={cm:=722013170140133/5000000000000000, cl:=1737988394677041/250000000000000, rm:=147/12800000, rl:=441/2560000, wa:=2563/6400000, wb:=653/1600000, wc:=207/512000, b00:=13684194643994107860487/25000000000000000000000, b01:=16055301984793311361967/40000000000000000000000, b10:=-3970134869022823691499431/500000000000000000000000, b11:=-20020133520051910437236039/1000000000000000000000000}, dm:=868714539463/125000000000000000, dl:=94520866835961/1000000000000000000, vl:=2501464414847830690603/125000000000000000000000, vh:=20202103850836922177769/1000000000000000000000000, ql:=195715786041/1000000000000, qh:=24575914133/125000000000, cutoff:=21, leaves:=[⟨124193580460873973822231/1000000000000000000000000,66967148653262271342119/500000000000000000000000,22⟩, ⟨66967148653262271342119/500000000000000000000000,5747/40000,20⟩]}

private def datum093 : ArcInput := {c:={cm:=722082119832037/5000000000000000, cl:=695213810771901/100000000000000, rm:=147/12800000, rl:=441/2560000, wa:=653/1600000, wb:=2661/6400000, wc:=5273/12800000, b00:=547405263807426763908501/1000000000000000000000000, b01:=200721227863385755727711/500000000000000000000000, b10:=-7943007574257187373574041/1000000000000000000000000, b11:=-10013427613437176089633427/500000000000000000000000}, dm:=3474842125333/500000000000000000, dl:=94529502224011/1000000000000000000, vl:=2525262981354615272221/125000000000000000000000, vh:=20390714798652841733587/1000000000000000000000000, ql:=97847321267/500000000000, qh:=49146589253/250000000000, cutoff:=21, leaves:=[⟨124018759483503892266413/1000000000000000000000000,133846886818455728125477/1000000000000000000000000,22⟩, ⟨133846886818455728125477/1000000000000000000000000,5747/40000,20⟩]}

private def datum094 : ArcInput := {c:={cm:=7221510691006741/50000000000000000, cl:=43452016576337/6250000000000, rm:=147/12800000, rl:=441/2560000, wa:=2661/6400000, wb:=271/640000, wc:=5371/12800000, b00:=273721371111876542192511/500000000000000000000000, b01:=50187797009769744537693/125000000000000000000000, b10:=-12415228602516113019711/1562500000000000000000, b11:=-10016789900581230596822051/500000000000000000000000}, dm:=6949652187217/1000000000000000000, dl:=23634534680333/250000000000000000, vl:=10195357399326420866793/500000000000000000000000, vh:=5144399260360727483647/250000000000000000000000, ql:=195673497581/1000000000000, qh:=196565399569/1000000000000, cutoff:=21, leaves:=[⟨30961416781626173266353/250000000000000000000000,133760340640572508004749/1000000000000000000000000,22⟩, ⟨133760340640572508004749/1000000000000000000000000,5747/40000,20⟩]}

private def datum095 : ArcInput := {c:={cm:=1444440035892059/10000000000000000, cl:=217265850381071/31250000000000, rm:=147/12800000, rl:=441/2560000, wa:=271/640000, wb:=2759/6400000, wc:=5469/12800000, b00:=68435027625834434819217/125000000000000000000000, b01:=401562310678378103874653/1000000000000000000000000, b10:=-1589697186473784281717389/200000000000000000000000, b11:=-5010076811098361090813091/250000000000000000000000}, dm:=868702515639/125000000000000000, dl:=47273388161733/500000000000000000, vl:=20577597041442909934587/1000000000000000000000000, vh:=830511890342335797193/40000000000000000000000, ql:=12228271949/62500000000, qh:=196544440737/1000000000000, cutoff:=21, leaves:=[⟨4946970268420895722807/40000000000000000000000,133674635433197935829289/1000000000000000000000000,22⟩, ⟨133674635433197935829289/1000000000000000000000000,5747/40000,20⟩]}

private def datum096 : ArcInput := {c:={cm:=722288966368093/5000000000000000, cl:=13905383575322757/2000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=2759/6400000, wb:=351/800000, wc:=5567/12800000, b00:=136879425038530484834969/250000000000000000000000, b01:=200811129765913049420847/500000000000000000000000, b10:=-1941217396190585072551/244140625000000000000, b11:=-20047037558045433565052129/1000000000000000000000000}, dm:=69495880639/10000000000000000, dl:=18911082999343/200000000000000000, vl:=648837414329949841557/31250000000000000000000, vh:=10473180032826705877413/500000000000000000000000, ql:=195631203341/1000000000000, qh:=98261740257/500000000000, cutoff:=21, leaves:=[⟨61752241809950644122587/500000000000000000000000,66794874444251818341137/500000000000000000000000,22⟩, ⟨66794874444251818341137/500000000000000000000000,5747/40000,20⟩]}

private def datum097 : ArcInput := {c:={cm:=7223579143668449/50000000000000000, cl:=6952876378616667/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=351/800000, wb:=2857/6400000, wc:=1133/2560000, b00:=27377758983201459533691/50000000000000000000000, b01:=100420555660722148778593/250000000000000000000000, b10:=-994245984144753102330473/125000000000000000000000, b11:=-20053770743597549308289661/1000000000000000000000000}, dm:=1737389001103/250000000000000000, dl:=94564054793847/1000000000000000000, vl:=837854402626136470193/40000000000000000000000, vh:=4225665628040155285093/200000000000000000000000, ql:=97805027027/500000000000, qh:=1965025189/10000000000, cutoff:=21, leaves:=[⟨24667261035432758314907/200000000000000000000000,66752829833875940150691/500000000000000000000000,22⟩, ⟨66752829833875940150691/500000000000000000000000,5747/40000,20⟩]}

private def datum098 : ArcInput := {c:={cm:=18060671548557/125000000000000, cl:=1738265246265351/250000000000000, rm:=147/12800000, rl:=441/2560000, wa:=2857/6400000, wb:=1453/3200000, wc:=5763/12800000, b00:=109518531906862602626131/200000000000000000000000, b01:=40174220001596416683819/100000000000000000000000, b10:=-497294386732255034116491/62500000000000000000000, b11:=-5015126700632378903640173/250000000000000000000000}, dm:=694952394567/100000000000000000, dl:=94572695661069/1000000000000000000, vl:=2641041017525097053183/125000000000000000000000, vh:=10654371168680017410087/500000000000000000000000, ql:=195588903321/1000000000000, qh:=196481555897/1000000000000, cutoff:=21, leaves:=[⟨61584840263575147589913/500000000000000000000000,133422347343361566435957/1000000000000000000000000,22⟩, ⟨133422347343361566435957/1000000000000000000000000,5747/40000,20⟩]}

private def datum099 : ArcInput := {c:={cm:=451559880683987/3125000000000000, cl:=3476622803498503/500000000000000, rm:=147/12800000, rl:=441/2560000, wa:=1453/3200000, wb:=591/1280000, wc:=5861/12800000, b00:=547630139762907179879067/1000000000000000000000000, b01:=200901095827721976447371/500000000000000000000000, b10:=-994931674841927953893541/125000000000000000000000, b11:=-627101429260070511234129/31250000000000000000000}, dm:=3474745944273/500000000000000000, dl:=9458133764327/100000000000000000, vl:=21308742337360034820173/1000000000000000000000000, vh:=671488806159026749267/31250000000000000000000, ql:=195567751143/1000000000000, qh:=196460591503/1000000000000, cutoff:=21, leaves:=[⟨3843892829059326188233/31250000000000000000000,33334948086338132105823/250000000000000000000000,22⟩, ⟨33334948086338132105823/250000000000000000000000,5747/40000,20⟩]}

private def datum100 : ArcInput := {c:={cm:=14451295116462573/100000000000000000, cl:=13906860488849663/2000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=591/1280000, wb:=751/1600000, wc:=5959/12800000, b00:=547667620347736786126163/1000000000000000000000000, b01:=80372439513144863178417/200000000000000000000000, b10:=-7962197506480119036922583/1000000000000000000000000, b11:=-20073987546457479107870951/1000000000000000000000000}, dm:=1737364958091/250000000000000000, dl:=94589980707857/1000000000000000000, vl:=21487641797088855976543/1000000000000000000000000, vh:=21665064043293294636141/1000000000000000000000000, ql:=195546597519/1000000000000, qh:=98219812859/500000000000, cutoff:=21, leaves:=[⟨122840937661500071363859/1000000000000000000000000,133257975911770401761897/1000000000000000000000000,22⟩, ⟨133257975911770401761897/1000000000000000000000000,5747/40000,20⟩]}

private def datum101 : ArcInput := {c:={cm:=14452674042570393/100000000000000000, cl:=6953614897346181/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=751/1600000, wb:=3053/6400000, wc:=6057/12800000, b00:=547705101286718618380493/1000000000000000000000000, b01:=401922217751207012409947/1000000000000000000000000, b10:=-7964942511213700590504269/1000000000000000000000000, b11:=-20080732234417686230576211/1000000000000000000000000}, dm:=6949427777779/1000000000000000000, dl:=94598624885417/1000000000000000000, vl:=1083253202164664731807/50000000000000000000000, vh:=2730130634466050600673/125000000000000000000000, ql:=3910508849/20000000000, qh:=12276166159/62500000000, cutoff:=21, leaves:=[⟨15334843240274718274327/125000000000000000000000,1065415040341890538631/8000000000000000000000,22⟩, ⟨1065415040341890538631/8000000000000000000000,5747/40000,20⟩]}

private def datum102 : ArcInput := {c:={cm:=451689155006583/3125000000000000, cl:=6953799565762473/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=3053/6400000, wb:=1551/3200000, wc:=1231/2560000, b00:=547742582577782372725577/1000000000000000000000000, b01:=401982252216287865788879/1000000000000000000000000, b10:=-3983844206600464376145723/500000000000000000000000, b11:=-20087479801686489579589717/1000000000000000000000000}, dm:=6949395724127/1000000000000000000, dl:=11825908768603/125000000000000000, vl:=21841045075728404805383/1000000000000000000000000, vh:=22015619455286739671367/1000000000000000000000000, ql:=12219017871/62500000000, qh:=98198844989/500000000000, cutoff:=21, leaves:=[⟨122517960751095693328633/1000000000000000000000000,26619297491560530309557/200000000000000000000000,22⟩, ⟨26619297491560530309557/200000000000000000000000,5747/40000,20⟩]}

private def datum103 : ArcInput := {c:={cm:=14455431869383203/100000000000000000, cl:=278159369987/40000000000, rm:=147/12800000, rl:=441/2560000, wa:=1551/3200000, wb:=3151/6400000, wc:=6253/12800000, b00:=547780064218840516322663/1000000000000000000000000, b01:=201021150482686070769263/500000000000000000000000, b10:=-7970435212705306233421263/1000000000000000000000000, b11:=-5023557562437038636466831/250000000000000000000000}, dm:=694936367173/100000000000000000, dl:=47307958254719/500000000000000000, vl:=11007809727643369835683/500000000000000000000000, vh:=11094410191623527672063/500000000000000000000000, ql:=24435390997/125000000000, qh:=196376720023/1000000000000, cutoff:=21, leaves:=[⟨61179274473456622327937/500000000000000000000000,66508390778164337168657/500000000000000000000000,22⟩, ⟨66508390778164337168657/500000000000000000000000,5747/40000,20⟩]}

private def datum104 : ArcInput := {c:={cm:=7228405385043857/50000000000000000, cl:=6954168949085147/1000000000000000, rm:=147/12800000, rl:=441/2560000, wa:=3151/6400000, wb:=1/2000, wc:=6351/12800000, b00:=109563509241562785693721/200000000000000000000000, b01:=402102364002860163003067/1000000000000000000000000, b10:=-1993295727497803588206429/250000000000000000000000, b11:=-10050491790043985086806011/500000000000000000000000}, dm:=6949331620797/1000000000000000000, dl:=47312281989589/500000000000000000, vl:=177510563065976442753/8000000000000000000000, vh:=5590169943749474241023/250000000000000000000000, ql:=195461968571/1000000000000, qh:=49088937169/250000000000, cutoff:=21, leaves:=[⟨30550119648564611508977/250000000000000000000000,66468873190309378106957/500000000000000000000000,22⟩, ⟨66468873190309378106957/500000000000000000000000,5747/40000,20⟩]}

private def datum105 : ArcInput := {c:={cm:=289172516815159/2000000000000000, cl:=1738603024361913/250000000000000, rm:=3/160000, rl:=9/32000, wa:=1/2000, wb:=41/80000, wc:=81/160000, b00:=273933442635608919442907/500000000000000000000000, b01:=402181448363010686275609/1000000000000000000000000, b10:=-3988400572979571367425239/500000000000000000000000, b11:=-20109877564582752171757657/1000000000000000000000000}, dm:=5701228872541/500000000000000000, dl:=6274201171789/40000000000000000, vl:=22360679774997896964091/1000000000000000000000000, vh:=4527692569068708313287/200000000000000000000000, ql:=97574686233/500000000000, qh:=196612882631/1000000000000, cutoff:=21, leaves:=[⟨24387278620898175286713/200000000000000000000000,50948421709088255792089/400000000000000000000000,22⟩, ⟨50948421709088255792089/400000000000000000000000,830035721505940015793/6250000000000000000000,22⟩, ⟨830035721505940015793/6250000000000000000000,5747/40000,20⟩]}

private def datum106 : ArcInput := {c:={cm:=14460877070814693/100000000000000000, cl:=3477356857063889/500000000000000, rm:=3/160000, rl:=9/32000, wa:=41/80000, wb:=21/40000, wc:=83/160000, b00:=136982020458543517164203/250000000000000000000000, b01:=402279571914474461129843/1000000000000000000000000, b10:=-3990645521645190399973693/500000000000000000000000, b11:=-20120915810444825049578923/1000000000000000000000000}, dm:=11402389687711/1000000000000000000, dl:=156879604377051/1000000000000000000, vl:=11319231422671770783217/500000000000000000000000, vh:=22912878474779200032941/1000000000000000000000000, ql:=9755736071/50000000000, qh:=196578736587/1000000000000, cutoff:=21, leaves:=[⟨121684489843680018967059/1000000000000000000000000,63591063414228871485127/500000000000000000000000,22⟩, ⟨63591063414228871485127/500000000000000000000000,132679763813235466973449/1000000000000000000000000,22⟩, ⟨132679763813235466973449/1000000000000000000000000,5747/40000,20⟩]}

private def datum107 : ArcInput := {c:={cm:=3615782069574143/25000000000000000, cl:=69550153721319/10000000000000, rm:=3/160000, rl:=9/32000, wa:=21/40000, wb:=43/80000, wc:=17/32000, b00:=273994639651285035846739/500000000000000000000000, b01:=402377733598871614230013/1000000000000000000000000, b10:=-7985783336490226969065187/1000000000000000000000000, b11:=-2013196175483888380311321/100000000000000000000000}, dm:=2280464328511/200000000000000000, dl:=156904185396089/1000000000000000000, vl:=1145643923738960001647/50000000000000000000000, vh:=5796011559684814845323/250000000000000000000000, ql:=24385008309/125000000000, qh:=196544586883/1000000000000, cutoff:=21, leaves:=[⟨30358958555645976404677/250000000000000000000000,50798254045592462281259/400000000000000000000000,22⟩, ⟨50798254045592462281259/400000000000000000000000,132555436005378405787587/1000000000000000000000000,22⟩, ⟨132555436005378405787587/1000000000000000000000000,5747/40000,20⟩]}

private def datum108 : ArcInput := {c:={cm:=1446537946320231/10000000000000000, cl:=6955317071465947/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=43/80000, wb:=11/20000, wc:=87/160000, b00:=54805047766732128283093/100000000000000000000000, b01:=402475933435399161373711/1000000000000000000000000, b10:=-998784753338717829929763/125000000000000000000000, b11:=-20143015404249465628923983/1000000000000000000000000}, dm:=11402253609893/1000000000000000000, dl:=156928772367019/1000000000000000000, vl:=23184046238739259381291/1000000000000000000000000, vh:=23452078799117147772829/1000000000000000000000000, ql:=195045407621/1000000000000, qh:=196510433521/1000000000000, cutoff:=21, leaves:=[⟨121190313579296059227171/1000000000000000000000000,126811513529639735157803/1000000000000000000000000,22⟩, ⟨126811513529639735157803/1000000000000000000000000,66216337843213245052601/500000000000000000000000,21⟩, ⟨66216337843213245052601/500000000000000000000000,5747/40000,20⟩]}

private def datum109 : ArcInput := {c:={cm:=3616907656382673/25000000000000000, cl:=1738904703033953/250000000000000, rm:=3/160000, rl:=9/32000, wa:=11/20000, wb:=9/16000, wc:=89/160000, b00:=548111676919327850833401/1000000000000000000000000, b01:=40257417144326757712689/100000000000000000000000, b10:=-7994775115099867618357647/1000000000000000000000000, b11:=-20154076765167423442220159/1000000000000000000000000}, dm:=11402185589347/1000000000000000000, dl:=39238341319483/250000000000000000, vl:=5863019699779286943207/250000000000000000000000, vh:=2964635306407855623749/125000000000000000000000, ql:=48752686217/250000000000, qh:=392952553/2000000000, cutoff:=21, leaves:=[⟨15118477702306841001251/125000000000000000000000,126629644563048019858111/1000000000000000000000000,22⟩, ⟨126629644563048019858111/1000000000000000000000000,132311429708698679905407/1000000000000000000000000,21⟩, ⟨132311429708698679905407/1000000000000000000000000,5747/40000,20⟩]}

private def datum110 : ArcInput := {c:={cm:=723494088264027/5000000000000000, cl:=6955920594147373/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=9/16000, wb:=23/40000, wc:=91/160000, b00:=548172877049474545997613/1000000000000000000000000, b01:=40267244764169825037379/100000000000000000000000, b10:=-1599854920562291466961843/200000000000000000000000, b11:=-10082572922044946834415723/500000000000000000000000}, dm:=1425264697663/125000000000000000, dl:=39244491037577/250000000000000000, vl:=23717082451262844989991/1000000000000000000000000, vh:=5994789404140899426997/250000000000000000000000, ql:=194976078213/1000000000000, qh:=9822105791/50000000000, cutoff:=21, leaves:=[⟨30177064479665124573003/250000000000000000000000,126449971792242899556259/1000000000000000000000000,22⟩, ⟨126449971792242899556259/1000000000000000000000000,132191647861495266370839/1000000000000000000000000,21⟩, ⟨132191647861495266370839/1000000000000000000000000,5747/40000,20⟩]}

private def datum111 : ArcInput := {c:={cm:=14472132882450597/100000000000000000, cl:=6956222417506537/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=23/40000, wb:=47/80000, wc:=93/160000, b00:=54823407804864359303063/100000000000000000000000, b01:=402770762049924118213933/1000000000000000000000000, b10:=-2000944122749054506301871/250000000000000000000000, b11:=-20176222647520604196740959/1000000000000000000000000}, dm:=11402049585687/1000000000000000000, dl:=78501284492773/500000000000000000, vl:=23979157616563597707987/1000000000000000000000000, vh:=24238399287081645070373/1000000000000000000000000, ql:=38988281531/200000000000, qh:=4910198787/25000000000, cutoff:=21, leaves:=[⟨120471527487838637929627/1000000000000000000000000,3156810599329212842373/25000000000000000000000,22⟩, ⟨3156810599329212842373/25000000000000000000000,132073282648779009129947/1000000000000000000000000,21⟩, ⟨132073282648779009129947/1000000000000000000000000,5747/40000,20⟩]}

private def datum112 : ArcInput := {c:={cm:=3618595994259919/25000000000000000, cl:=278260971288767/40000000000000, rm:=3/160000, rl:=9/32000, wa:=47/80000, wb:=3/5000, wc:=19/32000, b00:=8567113748557816131037/15625000000000000000000, b01:=201434557343595416572137/500000000000000000000000, b10:=-8008280780805622552528801/1000000000000000000000000, b11:=-630853349436549092451317/31250000000000000000000}, dm:=1425247700263/125000000000000000, dl:=15702717976587/100000000000000000, vl:=6059599821770411267593/250000000000000000000000, vh:=24494897427831780981973/1000000000000000000000000, ql:=194906733193/1000000000000, qh:=98186891741/500000000000, cutoff:=21, leaves:=[⟨120237540360962875018027/1000000000000000000000000,126096933632054532502821/1000000000000000000000000,22⟩, ⟨126096933632054532502821/1000000000000000000000000,131956289088036355001881/1000000000000000000000000,21⟩, ⟨131956289088036355001881/1000000000000000000000000,275631289088036355001881/2000000000000000000000000,20⟩, ⟨275631289088036355001881/2000000000000000000000000,5747/40000,20⟩]}

private def datum113 : ArcInput := {c:={cm:=452394845282701/3125000000000000, cl:=1739206547072809/250000000000000, rm:=3/160000, rl:=9/32000, wa:=3/5000, wb:=49/80000, wc:=97/160000, b00:=54835648261751128123627/100000000000000000000000, b01:=201483752786375823864587/500000000000000000000000, b10:=-400639373669618403980153/50000000000000000000000, b11:=-20198399453953452686587347/1000000000000000000000000}, dm:=11401913631259/1000000000000000000, dl:=78525898266879/500000000000000000, vl:=6123724356957945245493/250000000000000000000000, vh:=2474873734152916335403/100000000000000000000000, ql:=48718013707/250000000000, qh:=12271225739/62500000000, cutoff:=21, leaves:=[⟨12000621123530389764597/100000000000000000000000,125923436791855300227549/1000000000000000000000000,22⟩, ⟨125923436791855300227549/1000000000000000000000000,131840624527903533485033/1000000000000000000000000,21⟩, ⟨131840624527903533485033/1000000000000000000000000,275515624527903533485033/2000000000000000000000000,20⟩, ⟨275515624527903533485033/2000000000000000000000000,5747/40000,20⟩]}

private def datum114 : ArcInput := {c:={cm:=14478886098469793/100000000000000000, cl:=695712813572853/100000000000000, rm:=3/160000, rl:=9/32000, wa:=49/80000, wb:=1/1600, wc:=99/160000, b00:=274208843084455170762949/500000000000000000000000, b01:=201532967362938716150827/500000000000000000000000, b10:=-160345931398152732046151/20000000000000000000000, b11:=-1010474973499745648222373/50000000000000000000000}, dm:=11401845671917/1000000000000000000, dl:=78538209614781/500000000000000000, vl:=24748737341529163354029/1000000000000000000000000, vh:=25000000000000000000001/1000000000000000000000000, ql:=194837372559/1000000000000, qh:=196305436507/1000000000000, cutoff:=21, leaves:=[⟨119777459139026012999999/1000000000000000000000000,62875936361845910139841/500000000000000000000000,22⟩, ⟨62875936361845910139841/500000000000000000000000,32931562120615303379947/250000000000000000000000,21⟩, ⟨32931562120615303379947/250000000000000000000000,68850312120615303379947/500000000000000000000000,20⟩, ⟨68850312120615303379947/500000000000000000000000,5747/40000,20⟩]}

private def datum115 : ArcInput := {c:={cm:=226267767582943/1562500000000000, cl:=108709845695891/15625000000000, rm:=3/160000, rl:=9/32000, wa:=1/1600, wb:=51/80000, wc:=101/160000, b00:=548478890552749362508817/1000000000000000000000000, b01:=201582201082922462671451/500000000000000000000000, b10:=-401090403575255120527773/50000000000000000000000, b11:=-20220607236623629590073341/1000000000000000000000000}, dm:=5700888862601/500000000000000000, dl:=15710104791697/100000000000000000, vl:=1/40, vh:=25248762345905194883409/1000000000000000000000000, ql:=97401343193/500000000000, qh:=19627125753/100000000000, cutoff:=21, leaves:=[⟨119551207129453123116591/1000000000000000000000000,125582183720559021046233/1000000000000000000000000,22⟩, ⟨125582183720559021046233/1000000000000000000000000,131613122480372680697489/1000000000000000000000000,21⟩, ⟨131613122480372680697489/1000000000000000000000000,17205507655023292543593/125000000000000000000000,19⟩, ⟨17205507655023292543593/125000000000000000000000,5747/40000,18⟩]}

private def datum116 : ArcInput := {c:={cm:=1448338812956083/10000000000000000, cl:=13915464309445257/2000000000000000, rm:=3/160000, rl:=9/32000, wa:=51/80000, wb:=13/20000, wc:=103/160000, b00:=17141877992495514329779/31250000000000000000000, b01:=40326290791194293630737/100000000000000000000000, b10:=-2006580494834428375620571/250000000000000000000000, b11:=-20231722760375432810197193/1000000000000000000000000}, dm:=5700854895299/500000000000000000, dl:=39281420642491/250000000000000000, vl:=1578047646619074680213/62500000000000000000000, vh:=12747548783981962075071/500000000000000000000000, ql:=194767996309/1000000000000, qh:=196237074893/1000000000000, cutoff:=21, leaves:=[⟨59663691008926888924929/500000000000000000000000,3919197340340877294733/31250000000000000000000,22⟩, ⟨3919197340340877294733/31250000000000000000000,2054706405113625764911/15625000000000000000000,21⟩, ⟨2054706405113625764911/15625000000000000000000,4299628280113625764911/31250000000000000000000,19⟩, ⟨4299628280113625764911/31250000000000000000000,5747/40000,18⟩]}

private def datum117 : ArcInput := {c:={cm:=7242819555613053/50000000000000000, cl:=6958034226291163/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=13/20000, wb:=53/80000, wc:=21/32000, b00:=137150325445259533290721/250000000000000000000000, b01:=80672290396695502185283/200000000000000000000000, b10:=-1003854786819720679043161/125000000000000000000000, b11:=-20242846047792437703694907/1000000000000000000000000}, dm:=5700820933929/500000000000000000, dl:=157150323183201/1000000000000000000, vl:=25495097567963924150141/1000000000000000000000000, vh:=12869537676233750394747/500000000000000000000000, ql:=24341662791/125000000000, qh:=196202888597/1000000000000, cutoff:=21, leaves:=[⟨59552957058962850605253/500000000000000000000000,62624106985005496132561/500000000000000000000000,22⟩, ⟨62624106985005496132561/500000000000000000000000,32847618995001832044187/250000000000000000000000,21⟩, ⟨32847618995001832044187/250000000000000000000000,68766368995001832044187/500000000000000000000000,19⟩, ⟨68766368995001832044187/500000000000000000000000,5747/40000,18⟩]}

private def datum118 : ArcInput := {c:={cm:=362197251757569/2500000000000000, cl:=34791681696243/5000000000000, rm:=3/160000, rl:=9/32000, wa:=53/80000, wb:=27/40000, wc:=107/160000, b00:=34291406787944559196813/62500000000000000000000, b01:=25216252149984886874087/62500000000000000000000, b10:=-160707140366392506406693/20000000000000000000000, b11:=-158234196136122025750059/7812500000000000000000}, dm:=11401573957563/1000000000000000000, dl:=19646871223557/125000000000000000, vl:=25739075352467500789493/1000000000000000000000000, vh:=811898816047911231341/31250000000000000000000, ql:=97349302221/500000000000, qh:=196168698641/1000000000000, cutoff:=21, leaves:=[⟨3715210531735527424909/31250000000000000000000,125083831147270298121827/1000000000000000000000000,22⟩, ⟨125083831147270298121827/1000000000000000000000000,65640443715756766040609/500000000000000000000000,21⟩, ⟨65640443715756766040609/500000000000000000000000,137477943715756766040609/1000000000000000000000000,19⟩, ⟨137477943715756766040609/1000000000000000000000000,5747/40000,18⟩]}

private def datum119 : ArcInput := {c:={cm:=3622535251697407/25000000000000000, cl:=6958638493600773/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=27/40000, wb:=11/16000, wc:=109/160000, b00:=274361858114434771182299/500000000000000000000000, b01:=100889663795028426763447/250000000000000000000000, b10:=-160797563035527224723371/20000000000000000000000, b11:=-20265115939824091376192369/1000000000000000000000000}, dm:=2280301211861/200000000000000000, dl:=19649952796317/125000000000000000, vl:=25980762113533159402911/1000000000000000000000000, vh:=26220221204253788674787/1000000000000000000000000, ql:=3893278053/20000000000, qh:=3064601641/15625000000, cutoff:=21, leaves:=[⟨118669787357583186325213/1000000000000000000000000,124921118907856717402809/1000000000000000000000000,22⟩, ⟨124921118907856717402809/1000000000000000000000000,131172412605237811601873/1000000000000000000000000,21⟩, ⟨131172412605237811601873/1000000000000000000000000,17177963287827363225117/125000000000000000000000,19⟩, ⟨17177963287827363225117/125000000000000000000000,5747/40000,18⟩]}

private def datum120 : ArcInput := {c:={cm:=7246195960342647/50000000000000000, cl:=139178813787073/20000000000000, rm:=3/160000, rl:=9/32000, wa:=11/16000, wb:=7/10000, wc:=111/160000, b00:=54878492463710357948541/100000000000000000000000, b01:=40365731434387621486237/100000000000000000000000, b10:=-8044401696082743468057657/1000000000000000000000000, b11:=-20276262557555727244762647/1000000000000000000000000}, dm:=11401438172847/1000000000000000000, dl:=2456629389407/15625000000000000, vl:=13110110602126894337393/500000000000000000000000, vh:=26457513110645905905017/1000000000000000000000000, ql:=97314598477/500000000000, qh:=49025076937/250000000000, cutoff:=21, leaves:=[⟨118455004658034187094983/1000000000000000000000000,124760031887248201884437/1000000000000000000000000,22⟩, ⟨124760031887248201884437/1000000000000000000000000,65532510629082733961479/500000000000000000000000,21⟩, ⟨65532510629082733961479/500000000000000000000000,137370010629082733961479/1000000000000000000000000,19⟩, ⟨137370010629082733961479/1000000000000000000000000,5747/40000,18⟩]}

private def datum121 : ArcInput := {c:={cm:=14494642811988567/100000000000000000, cl:=6959242926513067/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=7/10000, wb:=57/80000, wc:=113/160000, b00:=548846133822585355069633/1000000000000000000000000, b01:=201878005955199170183549/500000000000000000000000, b10:=-4024463826196278717616431/500000000000000000000000, b11:=-20287416965186675969352003/1000000000000000000000000}, dm:=11401370298799/1000000000000000000, dl:=2457014773033/15625000000000000, vl:=3307189138830738238127/125000000000000000000000, vh:=26692695630078278027029/1000000000000000000000000, ql:=24324310919/125000000000, qh:=49016526703/250000000000, cutoff:=21, leaves:=[⟨118242331119508592972971/1000000000000000000000000,31150131684352115610273/250000000000000000000000,22⟩, ⟨31150131684352115610273/250000000000000000000000,26191736898321128325479/200000000000000000000000,21⟩, ⟨26191736898321128325479/200000000000000000000000,137316842245802820813697/1000000000000000000000000,19⟩, ⟨137316842245802820813697/1000000000000000000000000,5747/40000,18⟩]}

private def datum122 : ArcInput := {c:={cm:=7248446840349043/50000000000000000, cl:=6959545205084959/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=57/80000, wb:=29/40000, wc:=23/32000, b00:=274453671888042051555787/500000000000000000000000, b01:=201927373949518345003777/500000000000000000000000, b10:=-4026728010930342571199523/500000000000000000000000, b11:=-20298579169291685039943489/1000000000000000000000000}, dm:=1140130243667/100000000000000000, dl:=78636808005119/500000000000000000, vl:=6673173907519569506757/250000000000000000000000, vh:=13462912017836260078127/500000000000000000000000, ql:=48639943461/250000000000, qh:=39206380443/200000000000, cutoff:=21, leaves:=[⟨59015855734435834921873/500000000000000000000000,24888512400697304099763/200000000000000000000000,22⟩, ⟨24888512400697304099763/200000000000000000000000,130853374668991013665877/1000000000000000000000000,21⟩, ⟨130853374668991013665877/1000000000000000000000000,68632093667247753416469/500000000000000000000000,19⟩, ⟨68632093667247753416469/500000000000000000000000,5747/40000,18⟩]}

private def datum123 : ArcInput := {c:={cm:=1449914452681253/10000000000000000, cl:=278393901003009/40000000000000, rm:=3/160000, rl:=9/32000, wa:=29/40000, wb:=59/80000, wc:=117/160000, b00:=274484277244179022382989/500000000000000000000000, b01:=50494190291145433385419/125000000000000000000000, b10:=-503624175352635565592059/62500000000000000000000, b11:=-1269359323528253099405199/62500000000000000000000}, dm:=5700617293157/500000000000000000, dl:=78649146264153/500000000000000000, vl:=26925824035672520156253/1000000000000000000000000, vh:=27156951228000539309729/1000000000000000000000000, ql:=194525056431/1000000000000, qh:=97998846979/500000000000, cutoff:=21, leaves:=[⟨117823092805538446690271/1000000000000000000000000,15535762251255453121427/125000000000000000000000,22⟩, ⟨15535762251255453121427/125000000000000000000000,130749065340029083314277/1000000000000000000000000,21⟩, ⟨130749065340029083314277/1000000000000000000000000,68606016335007270828569/500000000000000000000000,19⟩, ⟨68606016335007270828569/500000000000000000000000,5747/40000,18⟩]}

private def datum124 : ArcInput := {c:={cm:=1450139535033063/10000000000000000, cl:=6960149886489743/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=59/80000, wb:=3/4000, wc:=119/160000, b00:=137257441487537054109119/250000000000000000000000, b01:=404052335220161842609283/1000000000000000000000000, b10:=-8062520004891836351589283/1000000000000000000000000, b11:=-5080231748313852805897809/250000000000000000000000}, dm:=11401166748207/1000000000000000000, dl:=4916342970409/31250000000000000, vl:=848654725875016853429/31250000000000000000000, vh:=27386127875258305672849/1000000000000000000000000, ql:=19449033511/100000000000, qh:=4899087051/25000000000, cutoff:=21, leaves:=[⟨117616424461299787327151/1000000000000000000000000,124131096755922923788589/1000000000000000000000000,22⟩, ⟨124131096755922923788589/1000000000000000000000000,65322865585307641262863/500000000000000000000000,21⟩, ⟨65322865585307641262863/500000000000000000000000,137160365585307641262863/1000000000000000000000000,19⟩, ⟨137160365585307641262863/1000000000000000000000000,5747/40000,18⟩]}

private def datum125 : ArcInput := {c:={cm:=2900729230250193/20000000000000000, cl:=6960452289334459/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=3/4000, wb:=61/80000, wc:=121/160000, b00:=549090978152198537417431/1000000000000000000000000, b01:=404151186591424539029293/1000000000000000000000000, b10:=-8067055620765807430807021/1000000000000000000000000, b11:=-20332112626296204461491/1000000000000000000000}, dm:=5700549460907/500000000000000000, dl:=39336915891299/250000000000000000, vl:=1711632992203644104553/62500000000000000000000, vh:=3451675317871018991941/125000000000000000000000, ql:=48613902471/250000000000, qh:=195929266461/1000000000000, cutoff:=21, leaves:=[⟨14676457233827460508059/125000000000000000000000,123977521816972739518931/1000000000000000000000000,22⟩, ⟨123977521816972739518931/1000000000000000000000000,65271673938990913172977/500000000000000000000000,21⟩, ⟨65271673938990913172977/500000000000000000000000,137109173938990913172977/1000000000000000000000000,19⟩, ⟨137109173938990913172977/1000000000000000000000000,5747/40000,18⟩]}

private def datum126 : ArcInput := {c:={cm:=14505896929572357/100000000000000000, cl:=1392150946723039/200000000000000, rm:=3/160000, rl:=9/32000, wa:=61/80000, wb:=31/40000, wc:=123/160000, b00:=549152191085221717017059/1000000000000000000000000, b01:=404250076462361161632369/1000000000000000000000000, b10:=-504474603401178005488797/62500000000000000000000, b11:=-158932078766992107402081/7812500000000000000000}, dm:=2280206221471/200000000000000000, dl:=157372358075879/1000000000000000000, vl:=27613402542968151935527/1000000000000000000000000, vh:=13919410907075054805299/500000000000000000000000, ql:=777683523/4000000000, qh:=97947523611/500000000000, cutoff:=21, leaves:=[⟨58604373225233052694701/500000000000000000000000,30956334563979516685027/250000000000000000000000,23⟩, ⟨30956334563979516685027/250000000000000000000000,26088378434122408898681/200000000000000000000000,21⟩, ⟨26088378434122408898681/200000000000000000000000,68529223042653011123351/500000000000000000000000,19⟩, ⟨68529223042653011123351/500000000000000000000000,5747/40000,18⟩]}

private def datum127 : ArcInput := {c:={cm:=906759230330831/6250000000000000, cl:=3480528609668969/500000000000000, rm:=3/160000, rl:=9/32000, wa:=31/40000, wb:=63/80000, wc:=1/1280, b00:=137303351184986643710457/250000000000000000000000, b01:=202174502426192676793149/500000000000000000000000, b10:=-807613410700809227251087/100000000000000000000000, b11:=-10177253683749679507897531/500000000000000000000000}, dm:=11400963304819/1000000000000000000, dl:=78698529295833/500000000000000000, vl:=27838821814150109610597/1000000000000000000000000, vh:=28062430400804560391879/1000000000000000000000000, ql:=19438614771/100000000000, qh:=97930412161/500000000000, cutoff:=21, leaves:=[⟨117007645488823580608121/1000000000000000000000000,24734902507749716800473/200000000000000000000000,23⟩, ⟨24734902507749716800473/200000000000000000000000,130341341692499056001577/1000000000000000000000000,21⟩, ⟨130341341692499056001577/1000000000000000000000000,34252042711562382000197/250000000000000000000000,19⟩, ⟨34252042711562382000197/250000000000000000000000,5747/40000,18⟩]}

private def datum128 : ArcInput := {c:={cm:=181379980230157/1250000000000000, cl:=6961359746508527/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=63/80000, wb:=1/1250, wc:=127/160000, b00:=549274619107067298141019/1000000000000000000000000, b01:=202223985890464483009023/500000000000000000000000, b10:=-8080676979689043414295011/1000000000000000000000000, b11:=-20365716488882985591984871/1000000000000000000000000}, dm:=285022387851/25000000000000000, dl:=78710882554243/500000000000000000, vl:=14031215200402280195939/500000000000000000000000, vh:=14142135623730950488017/500000000000000000000000, ql:=97175705381/500000000000, qh:=195826597761/1000000000000, cutoff:=21, leaves:=[⟨58404156020574829511983/500000000000000000000000,123525012457056404604733/1000000000000000000000000,23⟩, ⟨123525012457056404604733/1000000000000000000000000,26048334994274187280631/200000000000000000000000,21⟩, ⟨26048334994274187280631/200000000000000000000000,136958337485685468201577/1000000000000000000000000,19⟩, ⟨136958337485685468201577/1000000000000000000000000,5747/40000,18⟩]}

private def datum129 : ArcInput := {c:={cm:=3628162282232189/25000000000000000, cl:=3480831157566441/500000000000000, rm:=3/160000, rl:=9/32000, wa:=1/1250, wb:=13/16000, wc:=129/160000, b00:=549335834177281679369527/1000000000000000000000000, b01:=404546977267432225963023/1000000000000000000000000, b10:=-8085222273618573790598103/1000000000000000000000000, b11:=-2547116681618295741832079/125000000000000000000000}, dm:=11400827735109/1000000000000000000, dl:=15744647763349/100000000000000000, vl:=28284271247461900976033/1000000000000000000000000, vh:=14252192813739224739201/500000000000000000000000, ql:=194316669907/1000000000000, qh:=9789618377/50000000000, cutoff:=21, leaves:=[⟨58305352417037000760799/500000000000000000000000,123376807055814147157463/1000000000000000000000000,23⟩, ⟨123376807055814147157463/1000000000000000000000000,65071435685271382385821/500000000000000000000000,21⟩, ⟨65071435685271382385821/500000000000000000000000,136908935685271382385821/1000000000000000000000000,19⟩, ⟨136908935685271382385821/1000000000000000000000000,5747/40000,18⟩]}

private def datum130 : ArcInput := {c:={cm:=2902979963368097/20000000000000000, cl:=3480982462608461/500000000000000, rm:=3/160000, rl:=9/32000, wa:=13/16000, wb:=33/40000, wc:=131/160000, b00:=274698524970638646904129/500000000000000000000000, b01:=20232301066567360719833/50000000000000000000000, b10:=-1011221248744230280833733/125000000000000000000000, b11:=-10194079133158280447111929/500000000000000000000000}, dm:=1140075996803/100000000000000000, dl:=7873559808639/50000000000000000, vl:=28504385627478449478401/1000000000000000000000000, vh:=14361406616345071649627/500000000000000000000000, ql:=24285240643/125000000000, qh:=24469766707/125000000000, cutoff:=21, leaves:=[⟨58207392087873338350373/500000000000000000000000,61614933283067330996093/500000000000000000000000,23⟩, ⟨61614933283067330996093/500000000000000000000000,130044911044089774661457/1000000000000000000000000,21⟩, ⟨130044911044089774661457/1000000000000000000000000,17107494440255610916341/125000000000000000000000,19⟩, ⟨17107494440255610916341/125000000000000000000000,5747/40000,18⟩]}

private def datum131 : ArcInput := {c:={cm:=7258575241073219/50000000000000000, cl:=3481133788383261/500000000000000, rm:=3/160000, rl:=9/32000, wa:=33/40000, wb:=67/80000, wc:=133/160000, b00:=274729133194861117064991/500000000000000000000000, b01:=404745103992138763065969/1000000000000000000000000, b10:=-8094320129851592863574753/1000000000000000000000000, b11:=-637480966738343849339263/31250000000000000000000}, dm:=1425086526607/125000000000000000, dl:=6299836829343/40000000000000000, vl:=28722813232690143299253/1000000000000000000000000, vh:=2893959225697556368389/100000000000000000000000, ql:=24280897059/125000000000, qh:=12232743507/62500000000, cutoff:=21, leaves:=[⟨11622051187227596031611/100000000000000000000000,61542081171299381310389/500000000000000000000000,23⟩, ⟨61542081171299381310389/500000000000000000000000,25989554979013168349437/200000000000000000000000,21⟩, ⟨25989554979013168349437/200000000000000000000000,17101423430941615109199/125000000000000000000000,19⟩, ⟨17101423430941615109199/125000000000000000000000,5747/40000,18⟩]}

private def datum132 : ArcInput := {c:={cm:=3629850281211297/25000000000000000, cl:=6962570269787611/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=67/80000, wb:=17/20000, wc:=27/32000, b00:=34344967719580246159761/62500000000000000000000, b01:=404844225269281393287659/1000000000000000000000000, b10:=-202471817361740055648973/25000000000000000000000, b11:=-10205315733758946663144031/500000000000000000000000}, dm:=11400624469349/1000000000000000000, dl:=19690081413043/125000000000000000, vl:=28939592256975563683889/1000000000000000000000000, vh:=29154759474226502354371/1000000000000000000000000, ql:=194212423893/1000000000000, qh:=195689654907/1000000000000, cutoff:=21, leaves:=[⟨116027851149756028645629/1000000000000000000000000,122939666804777300900287/1000000000000000000000000,23⟩, ⟨122939666804777300900287/1000000000000000000000000,129851444536518200600191/1000000000000000000000000,21⟩, ⟨129851444536518200600191/1000000000000000000000000,27352644453651820060019/200000000000000000000000,19⟩, ⟨27352644453651820060019/200000000000000000000000,5747/40000,18⟩]}

private def datum133 : ArcInput := {c:={cm:=7260825872467669/50000000000000000, cl:=3481436502143047/500000000000000, rm:=3/160000, rl:=9/32000, wa:=17/20000, wb:=69/80000, wc:=137/160000, b00:=274790350651308906472961/500000000000000000000000, b01:=101235846295565860382481/250000000000000000000000, b10:=-1620685536993153188831871/200000000000000000000000, b11:=-10210939934318002855357213/500000000000000000000000}, dm:=178133699021/15625000000000000, dl:=157545387887583/1000000000000000000, vl:=2915475947422650235437/100000000000000000000000, vh:=14684175155588413233711/500000000000000000000000, ql:=38835533481/200000000000, qh:=195655410039/1000000000000, cutoff:=21, leaves:=[⟨57918383290719604766289/500000000000000000000000,122796353382609518133137/1000000000000000000000000,23⟩, ⟨122796353382609518133137/1000000000000000000000000,64877951127536506044379/500000000000000000000000,21⟩, ⟨64877951127536506044379/500000000000000000000000,136715451127536506044379/1000000000000000000000000,19⟩, ⟨136715451127536506044379/1000000000000000000000000,5747/40000,18⟩]}

private def datum134 : ArcInput := {c:={cm:=726195117120779/5000000000000000, cl:=13926351560535677/2000000000000000, rm:=3/160000, rl:=9/32000, wa:=69/80000, wb:=7/8000, wc:=139/160000, b00:=109928383949671664373051/200000000000000000000000, b01:=202521291875292288091647/500000000000000000000000, b10:=-2026996275624370476640469/250000000000000000000000, b11:=-5108284036408613698229369/250000000000000000000000}, dm:=11400489017373/1000000000000000000, dl:=78785065253761/500000000000000000, vl:=29368350311176826467421/1000000000000000000000000, vh:=29580398915498080212837/1000000000000000000000000, ql:=1516741461/7812500000, qh:=195621161511/1000000000000, cutoff:=21, leaves:=[⟨115647224019640346787163/1000000000000000000000000,61327098232665671898511/500000000000000000000000,23⟩, ⟨61327098232665671898511/500000000000000000000000,32415282744221890632837/250000000000000000000000,21⟩, ⟨32415282744221890632837/250000000000000000000000,68334032744221890632837/500000000000000000000000,19⟩, ⟨68334032744221890632837/500000000000000000000000,5747/40000,18⟩]}

private def datum135 : ArcInput := {c:={cm:=3631538229321099/25000000000000000, cl:=1392695719547761/200000000000000, rm:=3/160000, rl:=9/32000, wa:=7/8000, wb:=71/80000, wc:=141/160000, b00:=17178223088785897776461/31250000000000000000000, b01:=81028364198750775656711/200000000000000000000000, b10:=-4056272474111943592985729/500000000000000000000000, b11:=-10222200152586679997390827/500000000000000000000000}, dm:=11400421308893/1000000000000000000, dl:=31518975829513/200000000000000000, vl:=7395099728874520053209/250000000000000000000000, vh:=29790938219532462385131/1000000000000000000000000, ql:=97054071351/500000000000, qh:=4889672733/25000000000, cutoff:=21, leaves:=[⟨115459190532002604614869/1000000000000000000000000,765707320960472891049/6250000000000000000000,23⟩, ⟨765707320960472891049/6250000000000000000000,129567114235783775045227/1000000000000000000000000,21⟩, ⟨129567114235783775045227/1000000000000000000000000,136621057117891887522613/1000000000000000000000000,19⟩, ⟨136621057117891887522613/1000000000000000000000000,5747/40000,18⟩]}

private def datum136 : ArcInput := {c:={cm:=7264201734770251/50000000000000000, cl:=6963781456704841/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=71/80000, wb:=9/10000, wc:=143/160000, b00:=549764358571599889665781/1000000000000000000000000, b01:=202620548465647777200457/500000000000000000000000, b10:=-1623421444660541214387471/200000000000000000000000, b11:=-10227836176959493321131169/500000000000000000000000}, dm:=11400353611941/1000000000000000000, dl:=78809816905213/500000000000000000, vl:=2979093821953246238513/100000000000000000000000, vh:=30000000000000000000001/1000000000000000000000000, ql:=97036687243/500000000000, qh:=48888163367/250000000000, cutoff:=21, leaves:=[⟨115272634341793078999999/1000000000000000000000000,122373254215091933687043/1000000000000000000000000,23⟩, ⟨122373254215091933687043/1000000000000000000000000,129473836143394622458029/1000000000000000000000000,21⟩, ⟨129473836143394622458029/1000000000000000000000000,68287209035848655614507/500000000000000000000000,19⟩, ⟨68287209035848655614507/500000000000000000000000,5747/40000,18⟩]}

private def datum137 : ArcInput := {c:={cm:=726532699959123/5000000000000000, cl:=435255272323241/62500000000000, rm:=3/160000, rl:=9/32000, wa:=9/10000, wb:=73/80000, wc:=29/32000, b00:=137456394732581871086907/250000000000000000000000, b01:=405340411582745137576083/1000000000000000000000000, b10:=-8121671928893075121024331/1000000000000000000000000, b11:=-10233476149272278298931117/500000000000000000000000}, dm:=11400285926963/1000000000000000000, dl:=78822197260453/500000000000000000, vl:=3/100, vh:=7551903733496607542677/250000000000000000000000, ql:=194038602361/1000000000000, qh:=97759196977/500000000000, cutoff:=21, leaves:=[⟨28771881192977801707323/250000000000000000000000,30558605510438819959341/250000000000000000000000,23⟩, ⟨30558605510438819959341/250000000000000000000000,129381281361170186558243/1000000000000000000000000,21⟩, ⟨129381281361170186558243/1000000000000000000000000,136528140680585093279121/1000000000000000000000000,19⟩, ⟨136528140680585093279121/1000000000000000000000000,5747/40000,18⟩]}

private def datum138 : ArcInput := {c:={cm:=11626323604967/80000000000000, cl:=6964387299145817/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=73/80000, wb:=37/40000, wc:=147/160000, b00:=54988679990793828177743/100000000000000000000000, b01:=101359941241910922019967/250000000000000000000000, b10:=-101577988326932837601507/12500000000000000000000, b11:=-20478240145729855954926177/1000000000000000000000000}, dm:=11400218253023/1000000000000000000, dl:=31533832247503/200000000000000000, vl:=30207614933986430170707/1000000000000000000000000, vh:=30413812651491098444999/1000000000000000000000000, ql:=97001913163/500000000000, qh:=97742065389/500000000000, cutoff:=21, leaves:=[⟨114903832192343378555001/1000000000000000000000000,122096652611155563327913/1000000000000000000000000,23⟩, ⟨122096652611155563327913/1000000000000000000000000,5171577402964148355411/40000000000000000000000,21⟩, ⟨5171577402964148355411/40000000000000000000000,136482217537051854442637/1000000000000000000000000,19⟩, ⟨136482217537051854442637/1000000000000000000000000,5747/40000,18⟩]}

private def datum139 : ArcInput := {c:={cm:=1453515499061801/10000000000000000, cl:=6964690282632591/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=37/40000, wb:=3/3200, wc:=149/160000, b00:=109989604299003816987001/200000000000000000000000, b01:=405539157105551620528261/1000000000000000000000000, b10:=-8130808636246430472326867/1000000000000000000000000, b11:=-32014899847126854897831/1562500000000000000000}, dm:=11400150591301/1000000000000000000, dl:=31538786804963/200000000000000000, vl:=15206906325745549222499/500000000000000000000000, vh:=30618621784789726227467/1000000000000000000000000, ql:=193969046381/1000000000000, qh:=9772493197/50000000000, cutoff:=21, leaves:=[⟨114721527970799072772533/1000000000000000000000000,15244990556134413776977/125000000000000000000000,23⟩, ⟨15244990556134413776977/125000000000000000000000,8074892685378137925659/62500000000000000000000,21⟩, ⟨8074892685378137925659/62500000000000000000000,17054580185378137925659/125000000000000000000000,19⟩, ⟨17054580185378137925659/125000000000000000000000,5747/40000,18⟩]}

private def datum140 : ArcInput := {c:={cm:=7268702726204451/50000000000000000, cl:=1741248326909509/250000000000000, rm:=3/160000, rl:=9/32000, wa:=3/3200, wb:=19/20000, wc:=151/160000, b00:=275004621841071041427327/500000000000000000000000, b01:=202819294008020127272379/500000000000000000000000, b10:=-8135380640327533892214239/1000000000000000000000000, b11:=-20500839574531377522550959/1000000000000000000000000}, dm:=1425010367571/125000000000000000, dl:=39429678206629/250000000000000000, vl:=15309310892394863113733/500000000000000000000000, vh:=30822070014844882251251/1000000000000000000000000, ql:=96967131263/500000000000, qh:=1221347459/6250000000, cutoff:=21, leaves:=[⟨114540584426303569748749/1000000000000000000000000,60912108397390928407973/500000000000000000000000,23⟩, ⟨60912108397390928407973/500000000000000000000000,129107811196521237877297/1000000000000000000000000,21⟩, ⟨129107811196521237877297/1000000000000000000000000,17048925699782577367331/125000000000000000000000,19⟩, ⟨17048925699782577367331/125000000000000000000000,5747/40000,18⟩]}

private def datum141 : ArcInput := {c:={cm:=45436424661187/312500000000000, cl:=1741324093542033/250000000000000, rm:=3/160000, rl:=9/32000, wa:=19/20000, wb:=77/80000, wc:=153/160000, b00:=550070466459889107552263/1000000000000000000000000, b01:=405738057718687307309133/1000000000000000000000000, b10:=-8139955079558843697005261/1000000000000000000000000, b11:=-20512151169540283161147087/1000000000000000000000000}, dm:=11400015301519/1000000000000000000, dl:=39435874419901/250000000000000000, vl:=24657656011875905801/800000000000000000000, vh:=15512092057488570745167/500000000000000000000000, ql:=4847486869/25000000000, qh:=97690659639/500000000000, cutoff:=21, leaves:=[⟨57180487392759869754833/500000000000000000000000,121689509568273980714463/1000000000000000000000000,23⟩, ⟨121689509568273980714463/1000000000000000000000000,129018006378849320476309/1000000000000000000000000,21⟩, ⟨129018006378849320476309/1000000000000000000000000,68173251594712330119077/500000000000000000000000,19⟩, ⟨68173251594712330119077/500000000000000000000000,5747/40000,18⟩]}

private def datum142 : ArcInput := {c:={cm:=727095315406471/5000000000000000, cl:=6965599482228761/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=77/80000, wb:=39/40000, wc:=31/32000, b00:=275065844909408244716359/500000000000000000000000, b01:=405837566233087086215119/1000000000000000000000000, b10:=-4072265977550170237582171/500000000000000000000000, b11:=-20523470693894131274750459/1000000000000000000000000}, dm:=11399947673853/1000000000000000000, dl:=78884144288107/500000000000000000, vl:=31024184114977141490333/1000000000000000000000000, vh:=6244997998398398205847/200000000000000000000000, ql:=193864683083/1000000000000, qh:=195347041453/1000000000000, cutoff:=21, leaves:=[⟨22836534628325671194153/200000000000000000000000,121555783339436720928841/1000000000000000000000000,23⟩, ⟨121555783339436720928841/1000000000000000000000000,128928855559624480619227/1000000000000000000000000,21⟩, ⟨128928855559624480619227/1000000000000000000000000,136301927779812240309613/1000000000000000000000000,19⟩, ⟨136301927779812240309613/1000000000000000000000000,5747/40000,18⟩]}

private def datum143 : ArcInput := {c:={cm:=1818019587757029/12500000000000000, cl:=1741475657956453/250000000000000, rm:=3/160000, rl:=9/32000, wa:=39/40000, wb:=79/80000, wc:=157/160000, b00:=275096456874734109463057/500000000000000000000000, b01:=202968556789421984357169/500000000000000000000000, b10:=-4074555634056084312763289/500000000000000000000000, b11:=-4106959630861147544952261/200000000000000000000000}, dm:=2279976011601/200000000000000000, dl:=4931033923053/31250000000000000, vl:=15612494995995995514617/500000000000000000000000, vh:=31424512724941336789257/1000000000000000000000000, ql:=38765977499/200000000000, qh:=97656379983/500000000000, cutoff:=21, leaves:=[⟨114005654415562978210743/1000000000000000000000000,60711509649485124003563/500000000000000000000000,23⟩, ⟨60711509649485124003563/500000000000000000000000,128840346199313498671417/1000000000000000000000000,21⟩, ⟨128840346199313498671417/1000000000000000000000000,34064418274914187333927/250000000000000000000000,19⟩, ⟨34064418274914187333927/250000000000000000000000,5747/40000,18⟩]}

private def datum144 : ArcInput := {c:={cm:=909150442084921/6250000000000000, cl:=1741551455741307/250000000000000, rm:=3/160000, rl:=9/32000, wa:=79/80000, wb:=1/1000, wc:=159/160000, b00:=550254138242390173651419/1000000000000000000000000, b01:=81207339955114670932111/200000000000000000000000, b10:=-8153693019755676346337881/1000000000000000000000000, b11:=-10273066778747429095675709/500000000000000000000000}, dm:=569990622659/50000000000000000, dl:=157817888531819/1000000000000000000, vl:=3928064090617667098657/125000000000000000000000, vh:=31622776601683793319989/1000000000000000000000000, ql:=48448771999/250000000000, qh:=3051226169/15625000000, cutoff:=21, leaves:=[⟨113829894319450386680011/1000000000000000000000000,24258239846193929346739/200000000000000000000000,23⟩, ⟨24258239846193929346739/200000000000000000000000,12875246615397976448913/100000000000000000000000,21⟩, ⟨12875246615397976448913/100000000000000000000000,27242746615397976448913/200000000000000000000000,19⟩, ⟨27242746615397976448913/200000000000000000000000,5747/40000,18⟩]}

private def datum145 : ArcInput := {c:={cm:=14548657422035477/100000000000000000, cl:=696650905565291/100000000000000, rm:=3/160000, rl:=9/32000, wa:=1/1000, wb:=81/80000, wc:=161/160000, b00:=550315363288109031905059/1000000000000000000000000, b01:=406136324842903455091689/1000000000000000000000000, b10:=-203956930279795493733311/25000000000000000000000, b11:=-20557476910187733443494959/1000000000000000000000000}, dm:=11399744860101/1000000000000000000, dl:=78921348800023/500000000000000000, vl:=7905694150420948329997/250000000000000000000000, vh:=15909902576697319299019/500000000000000000000000, ql:=38752056917/200000000000, qh:=48811046501/250000000000, cutoff:=21, leaves:=[⟨56827684661050015200981/500000000000000000000000,12116030548704244981049/100000000000000000000000,23⟩, ⟨12116030548704244981049/100000000000000000000000,6433260182901414993683/50000000000000000000000,21⟩, ⟨6433260182901414993683/50000000000000000000000,13617010182901414993683/100000000000000000000000,19⟩, ⟨13617010182901414993683/100000000000000000000000,5747/40000,18⟩]}

private def datum146 : ArcInput := {c:={cm:=1818863468510639/12500000000000000, cl:=6966812329894697/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=81/80000, wb:=41/40000, wc:=163/160000, b00:=68797073609641437975947/125000000000000000000000, b01:=406235988800477353230999/1000000000000000000000000, b10:=-2040715960895267365206721/250000000000000000000000, b11:=-2056882821911710829562671/100000000000000000000000}, dm:=11399677278313/1000000000000000000, dl:=78933756360519/500000000000000000, vl:=31819805153394638598037/1000000000000000000000000, vh:=16007810593582121716221/500000000000000000000000, ql:=96862738631/500000000000, qh:=195209893529/1000000000000, cutoff:=21, leaves:=[⟨56741028308204281783779/500000000000000000000000,30257580240464953931831/250000000000000000000000,23⟩, ⟨30257580240464953931831/250000000000000000000000,16072318413488317977277/125000000000000000000000,21⟩, ⟨16072318413488317977277/125000000000000000000000,34031693413488317977277/250000000000000000000000,19⟩, ⟨34031693413488317977277/250000000000000000000000,5747/40000,17⟩]}

private def datum147 : ArcInput := {c:={cm:=14553158051505957/100000000000000000, cl:=34835578228483/5000000000000, rm:=3/160000, rl:=9/32000, wa:=41/40000, wb:=83/80000, wc:=33/32000, b00:=550437814999981119616857/1000000000000000000000000, b01:=203167845833970960289851/500000000000000000000000, b10:=-2041863229521584140136749/250000000000000000000000, b11:=-20580187491022933386927187/1000000000000000000000000}, dm:=1424951213447/125000000000000000, dl:=157892333889697/1000000000000000000, vl:=32015621187164243432441/1000000000000000000000000, vh:=32210246816812813736611/1000000000000000000000000, ql:=193690666027/1000000000000, qh:=195175597391/1000000000000, cutoff:=21, leaves:=[⟨113309934088539180263389/1000000000000000000000000,24180245814009094487419/200000000000000000000000,23⟩, ⟨24180245814009094487419/200000000000000000000000,12849248604669698162473/100000000000000000000000,21⟩, ⟨12849248604669698162473/100000000000000000000000,27216748604669698162473/200000000000000000000000,19⟩, ⟨27216748604669698162473/200000000000000000000000,5747/40000,17⟩]}

private def datum148 : ArcInput := {c:={cm:=909713020768539/6250000000000000, cl:=6967419003064479/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=83/80000, wb:=21/20000, wc:=167/160000, b00:=68812380205893126546267/125000000000000000000000, b01:=50804429183120252010131/125000000000000000000000, b10:=-4086022217934386468587323/500000000000000000000000, b11:=-10295777366325671396372427/500000000000000000000000}, dm:=2279908429663/200000000000000000, dl:=157917161127099/1000000000000000000, vl:=3221024681681281373661/100000000000000000000000, vh:=3240370349203930115483/100000000000000000000000, ql:=302587267/1562500000, qh:=19514129759/100000000000, cutoff:=21, leaves:=[⟨11313898028877862384517/100000000000000000000000,60386506862157016880641/500000000000000000000000,23⟩, ⟨60386506862157016880641/500000000000000000000000,32101752287385672293547/250000000000000000000000,21⟩, ⟨32101752287385672293547/250000000000000000000000,68020502287385672293547/500000000000000000000000,19⟩, ⟨68020502287385672293547/500000000000000000000000,5747/40000,17⟩]}

private def datum149 : ArcInput := {c:={cm:=14557658590455597/100000000000000000, cl:=3483861201002123/500000000000000, rm:=3/160000, rl:=9/32000, wa:=21/20000, wb:=17/16000, wc:=169/160000, b00:=550560268809112275340961/1000000000000000000000000, b01:=406535214211213862335461/1000000000000000000000000, b10:=-4088319199045368012569149/500000000000000000000000, b11:=-4120585990151091281974109/200000000000000000000000}, dm:=11399474600341/1000000000000000000, dl:=39485498608511/250000000000000000, vl:=32403703492039301154829/1000000000000000000000000, vh:=6519202405202648714583/200000000000000000000000, ql:=9681051591/50000000000, qh:=97553497063/500000000000, cutoff:=21, leaves:=[⟨22593834880788477085417/200000000000000000000000,60322829657388559667951/500000000000000000000000,23⟩, ⟨60322829657388559667951/500000000000000000000000,128322106209851412890601/1000000000000000000000000,21⟩, ⟨128322106209851412890601/1000000000000000000000000,1359985531049257064453/10000000000000000000000,19⟩, ⟨1359985531049257064453/10000000000000000000000,5747/40000,17⟩]}

private def datum150 : ArcInput := {c:={cm:=7279954412990673/50000000000000000, cl:=4355016151576141/625000000000000, rm:=3/160000, rl:=9/32000, wa:=17/16000, wb:=43/40000, wc:=171/160000, b00:=275310748238179957780871/500000000000000000000000, b01:=406635033926383282417939/1000000000000000000000000, b10:=-8181234805914776534276761/1000000000000000000000000, b11:=-10307156576047518228471669/500000000000000000000000}, dm:=11399407063701/1000000000000000000, dl:=7898341690701/50000000000000000, vl:=16298006013006621786457/500000000000000000000000, vh:=32787192621510003261721/1000000000000000000000000, ql:=193586208847/1000000000000, qh:=195072686999/1000000000000, cutoff:=21, leaves:=[⟨112800496231239755738279/1000000000000000000000000,60259575344670962942053/500000000000000000000000,23⟩, ⟨60259575344670962942053/500000000000000000000000,32059441781556987647351/250000000000000000000000,21⟩, ⟨32059441781556987647351/250000000000000000000000,67978191781556987647351/500000000000000000000000,19⟩, ⟨67978191781556987647351/500000000000000000000000,5747/40000,17⟩]}

private def datum151 : ArcInput := {c:={cm:=2912431807774487/20000000000000000, cl:=696832932462309/100000000000000, rm:=3/160000, rl:=9/32000, wa:=43/40000, wb:=87/80000, wc:=173/160000, b00:=344176702899591421491/625000000000000000000, b01:=406734892630170482746113/1000000000000000000000000, b10:=-2046458415125766509102243/250000000000000000000000, b11:=-20625704343436410828631377/1000000000000000000000000}, dm:=11399339538237/1000000000000000000, dl:=157991679263803/1000000000000000000, vl:=819679815537750081543/25000000000000000000000, vh:=32977264895682297927343/1000000000000000000000000, ql:=193551381961/1000000000000, qh:=12189898513/62500000000, cutoff:=21, leaves:=[⟨112632926153503815072657/1000000000000000000000000,12039347313513257877347/100000000000000000000000,23⟩, ⟨12039347313513257877347/100000000000000000000000,6407699104504419292449/50000000000000000000000,21⟩, ⟨6407699104504419292449/50000000000000000000000,13591449104504419292449/100000000000000000000000,19⟩, ⟨13591449104504419292449/100000000000000000000000,5747/40000,17⟩]}

private def datum152 : ArcInput := {c:={cm:=1456440922912723/10000000000000000, cl:=3484316424157003/500000000000000, rm:=3/160000, rl:=9/32000, wa:=87/80000, wb:=11/10000, wc:=7/6400, b00:=550743953288535831838423/1000000000000000000000000, b01:=1017086975855709710873/2500000000000000000000, b10:=-1638086992603869807898601/200000000000000000000000, b11:=-1289818970722060586995513/62500000000000000000000}, dm:=712454501507/62500000000000000, dl:=158016530797997/1000000000000000000, vl:=16488632447841148963671/500000000000000000000000, vh:=663324958071079969823/20000000000000000000000, ql:=96758275581/500000000000, qh:=39000812351/200000000000, cutoff:=21, leaves:=[⟨2249328902313883790177/20000000000000000000000,15033576545108722988059/125000000000000000000000,23⟩, ⟨15033576545108722988059/125000000000000000000000,8004421348369574329353/62500000000000000000000,21⟩, ⟨8004421348369574329353/62500000000000000000000,16984108848369574329353/125000000000000000000000,19⟩, ⟨16984108848369574329353/125000000000000000000000,5747/40000,17⟩]}

private def datum153 : ArcInput := {c:={cm:=14566659396744303/100000000000000000, cl:=3484468206800217/500000000000000, rm:=3/160000, rl:=9/32000, wa:=11/10000, wb:=89/80000, wc:=177/160000, b00:=550805182414364263492737/1000000000000000000000000, b01:=406934727082448110996549/1000000000000000000000000, b10:=-8195038714626205831385047/1000000000000000000000000, b11:=-20648510723224473393355859/1000000000000000000000000}, dm:=11399204520969/1000000000000000000, dl:=79020694200097/500000000000000000, vl:=33166247903553998491149/1000000000000000000000000, vh:=4169270020039479285153/125000000000000000000000, ql:=193481716449/1000000000000, qh:=97484871819/500000000000, cutoff:=21, leaves:=[⟨14037629325325778339847/125000000000000000000000,60072277240074524205573/500000000000000000000000,23⟩, ⟨60072277240074524205573/500000000000000000000000,127988036320099365607431/1000000000000000000000000,21⟩, ⟨127988036320099365607431/1000000000000000000000000,27166303632009936560743/200000000000000000000000,19⟩, ⟨27166303632009936560743/200000000000000000000000,5747/40000,17⟩]}

private def datum154 : ArcInput := {c:={cm:=14568909541722083/100000000000000000, cl:=6969240020488301/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=89/80000, wb:=9/8000, wc:=179/160000, b00:=275433206003634389023497/500000000000000000000000, b01:=101758675717599315002633/250000000000000000000000, b10:=-8199644916487426045835087/1000000000000000000000000, b11:=-20659925925237672776251911/1000000000000000000000000}, dm:=2849784257283/250000000000000000, dl:=158066252088559/1000000000000000000, vl:=33354160160315834281223/1000000000000000000000000, vh:=16770509831248422723069/500000000000000000000000, ql:=96723438911/500000000000, qh:=194935421857/1000000000000, cutoff:=21, leaves:=[⟨56068338308847426276931/500000000000000000000000,60010642997781045811117/500000000000000000000000,23⟩, ⟨60010642997781045811117/500000000000000000000000,31976464332593681937039/250000000000000000000000,21⟩, ⟨31976464332593681937039/250000000000000000000000,67895214332593681937039/500000000000000000000000,19⟩, ⟨67895214332593681937039/500000000000000000000000,5747/40000,17⟩]}

private def datum155 : ArcInput := {c:={cm:=582846386562359/4000000000000000, cl:=6969543668983549/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=9/8000, wb:=91/80000, wc:=181/160000, b00:=550927642057675965256131/1000000000000000000000000, b01:=203567358862937741602227/500000000000000000000000, b10:=-8204253569767095401927201/1000000000000000000000000, b11:=-322989830381031870093251/15625000000000000000000}, dm:=11399069548403/1000000000000000000, dl:=39522780466039/250000000000000000, vl:=33541019662496845446137/1000000000000000000000000, vh:=8431710977020025915969/250000000000000000000000, ql:=193412035281/1000000000000, qh:=194901096413/1000000000000, cutoff:=21, leaves:=[⟨27993338415740310834031/250000000000000000000000,119898793783610054391413/1000000000000000000000000,23⟩, ⟨119898793783610054391413/1000000000000000000000000,63912097927870018130471/500000000000000000000000,21⟩, ⟨63912097927870018130471/500000000000000000000000,135749597927870018130471/1000000000000000000000000,19⟩, ⟨135749597927870018130471/1000000000000000000000000,5747/40000,17⟩]}

private def datum156 : ArcInput := {c:={cm:=7286704881876757/50000000000000000, cl:=4356154599432529/625000000000000, rm:=3/160000, rl:=9/32000, wa:=91/80000, wb:=23/20000, wc:=183/160000, b00:=550988872555991332901687/1000000000000000000000000, b01:=407234771668642809756491/1000000000000000000000000, b10:=-820886467562871557787141/100000000000000000000000, b11:=-20682780387469615634380337/1000000000000000000000000}, dm:=11399002078721/1000000000000000000, dl:=79057998861851/500000000000000000, vl:=269814751264640829311/8000000000000000000000, vh:=33911649915626340695323/1000000000000000000000000, ql:=96688594413/500000000000, qh:=38973353461/200000000000, cutoff:=21, leaves:=[⟨111811048719830078304677/1000000000000000000000000,119777065080360777484271/1000000000000000000000000,23⟩, ⟨119777065080360777484271/1000000000000000000000000,63871521693453592494757/500000000000000000000000,21⟩, ⟨63871521693453592494757/500000000000000000000000,135709021693453592494757/1000000000000000000000000,19⟩, ⟨135709021693453592494757/1000000000000000000000000,5747/40000,17⟩]}

private def datum157 : ArcInput := {c:={cm:=455489370025127/3125000000000000, cl:=217817221588117/31250000000000, rm:=3/160000, rl:=9/32000, wa:=23/20000, wb:=93/80000, wc:=37/32000, b00:=551050103492623929055679/1000000000000000000000000, b01:=407334864718467811615627/1000000000000000000000000, b10:=-8213478235237164906531791/1000000000000000000000000, b11:=-20694219661295488560612659/1000000000000000000000000}, dm:=2279786924039/200000000000000000, dl:=158140879678449/1000000000000000000, vl:=16955824957813170347661/500000000000000000000000, vh:=34095454242464639731897/1000000000000000000000000, ql:=24167792307/125000000000, qh:=194832434533/1000000000000, cutoff:=21, leaves:=[⟨111649745230955805268103/1000000000000000000000000,23931217493561156661097/200000000000000000000000,23⟩, ⟨23931217493561156661097/200000000000000000000000,12766239164520385553699/100000000000000000000000,21⟩, ⟨12766239164520385553699/100000000000000000000000,27133739164520385553699/200000000000000000000000,19⟩, ⟨27133739164520385553699/200000000000000000000000,5747/40000,17⟩]}

private def datum158 : ArcInput := {c:={cm:=728895494760457/5000000000000000, cl:=6970454864172519/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=93/80000, wb:=47/40000, wc:=187/160000, b00:=137777833714489319440203/250000000000000000000000, b01:=203717498447566448204941/500000000000000000000000, b10:=-64203861326222210701979/7812500000000000000000, b11:=-5176416743169299554318603/250000000000000000000000}, dm:=11398867172789/1000000000000000000, dl:=158165767730997/1000000000000000000, vl:=4261931780308079966487/125000000000000000000000, vh:=856956825050130515617/25000000000000000000000, ql:=48326871043/250000000000, qh:=97399049049/500000000000, cutoff:=21, leaves:=[⟨2787235677072834759383/25000000000000000000000,23907169772175137330251/200000000000000000000000,23⟩, ⟨23907169772175137330251/200000000000000000000000,12758223257391712443417/100000000000000000000000,21⟩, ⟨12758223257391712443417/100000000000000000000000,27125723257391712443417/200000000000000000000000,19⟩, ⟨27125723257391712443417/200000000000000000000000,5747/40000,17⟩]}

private def datum159 : ArcInput := {c:={cm:=14580159926967107/100000000000000000, cl:=6970758679156309/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=47/40000, wb:=19/16000, wc:=189/160000, b00:=551172566642379471883353/1000000000000000000000000, b01:=20376758410921608611393/50000000000000000000000, b10:=-822271272035194856374137/100000000000000000000000, b11:=-2589640291054427037285111/125000000000000000000000}, dm:=2849699934107/250000000000000000, dl:=2471729091949/15625000000000000, vl:=34278273002005220624679/1000000000000000000000000, vh:=3446012188022555441989/100000000000000000000000, ql:=48318156493/250000000000, qh:=97381878999/500000000000, cutoff:=21, leaves:=[⟨11133007858970908758011/100000000000000000000000,119416337495075609013861/1000000000000000000000000,23⟩, ⟨119416337495075609013861/1000000000000000000000000,127502558330050406009241/1000000000000000000000000,21⟩, ⟨127502558330050406009241/1000000000000000000000000,6779438958251260150231/50000000000000000000000,19⟩, ⟨6779438958251260150231/50000000000000000000000,5747/40000,17⟩]}

private def datum160 : ArcInput := {c:={cm:=7291204968038169/50000000000000000, cl:=6971062535777059/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=19/16000, wb:=3/2500, wc:=191/160000, b00:=275616899418131555377513/500000000000000000000000, b01:=8152707574163370220303/20000000000000000000000, b10:=-1645466729637807541004999/200000000000000000000000, b11:=-20728585735397443703501869/1000000000000000000000000}, dm:=2279746462171/200000000000000000, dl:=791077810613/5000000000000000, vl:=34460121880225554419889/1000000000000000000000000, vh:=34641016151377545870549/1000000000000000000000000, ql:=193237763857/1000000000000, qh:=97364707117/500000000000, cutoff:=21, leaves:=[⟨111171684477074979129451/1000000000000000000000000,14912192739338098943793/125000000000000000000000,23⟩, ⟨14912192739338098943793/125000000000000000000000,127423361276469861033563/1000000000000000000000000,21⟩, ⟨127423361276469861033563/1000000000000000000000000,135549180638234930516781/1000000000000000000000000,19⟩, ⟨135549180638234930516781/1000000000000000000000000,5747/40000,17⟩]}

private def datum161 : ArcInput := {c:={cm:=2916931984507083/20000000000000000, cl:=6971366434040599/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=3/2500, wb:=97/80000, wc:=193/160000, b00:=551295031429953176622189/1000000000000000000000000, b01:=407735628384162673598649/1000000000000000000000000, b10:=-8231957034431960840378459/1000000000000000000000000, b11:=-20740057200397064990753711/1000000000000000000000000}, dm:=2849666224111/250000000000000000, dl:=158240468476529/1000000000000000000, vl:=8660254037844386467637/250000000000000000000000, vh:=3482097069296029834617/100000000000000000000000, ql:=96601448913/500000000000, qh:=194695066807/1000000000000, cutoff:=21, leaves:=[⟨11101422986749740765383/100000000000000000000000,29794862740406755286317/250000000000000000000000,23⟩, ⟨29794862740406755286317/250000000000000000000000,25468926794883602819369/200000000000000000000000,21⟩, ⟨25468926794883602819369/200000000000000000000000,67754908493604503524211/500000000000000000000000,19⟩, ⟨67754908493604503524211/500000000000000000000000,5747/40000,17⟩]}

private def datum162 : ArcInput := {c:={cm:=3646727471585643/25000000000000000, cl:=6971670373952923/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=97/80000, wb:=49/40000, wc:=39/32000, b00:=110271252882763065435057/200000000000000000000000, b01:=203917958633121085417977/500000000000000000000000, b10:=-514786430015478487421379/62500000000000000000000, b11:=-20751536730275527137991917/1000000000000000000000000}, dm:=11398597492753/1000000000000000000, dl:=3956634523163/25000000000000000, vl:=34820970692960298346169/1000000000000000000000000, vh:=35000000000000000000001/1000000000000000000000000, ql:=193168027879/1000000000000, qh:=97330357857/500000000000, cutoff:=21, leaves:=[⟨110857700265932966999999/1000000000000000000000000,119062053764560716246661/1000000000000000000000000,23⟩, ⟨119062053764560716246661/1000000000000000000000000,127266369176373810831107/1000000000000000000000000,21⟩, ⟨127266369176373810831107/1000000000000000000000000,135470684588186905415553/1000000000000000000000000,19⟩, ⟨135470684588186905415553/1000000000000000000000000,5747/40000,17⟩]}

private def datum163 : ArcInput := {c:={cm:=14589159827496279/100000000000000000, cl:=1742993588879979/250000000000000, rm:=3/160000, rl:=9/32000, wa:=49/40000, wb:=99/80000, wc:=197/160000, b00:=13785437444454510864323/25000000000000000000000, b01:=407936245374248365040231/1000000000000000000000000, b10:=-515075699175093239976397/62500000000000000000000, b11:=-20763024331880350954677493/1000000000000000000000000}, dm:=11398530100043/1000000000000000000, dl:=31658059897513/200000000000000000, vl:=7/200, vh:=35178118198675721659243/1000000000000000000000000, ql:=193133154017/1000000000000, qh:=97313180479/500000000000, cutoff:=21, leaves:=[⟨110702081546187025340757/1000000000000000000000000,11894533972885957790651/100000000000000000000000,23⟩, ⟨11894533972885957790651/100000000000000000000000,6359427990961985930217/50000000000000000000000,21⟩, ⟨6359427990961985930217/50000000000000000000000,13543177990961985930217/100000000000000000000000,19⟩, ⟨13543177990961985930217/100000000000000000000000,5747/40000,17⟩]}

private def datum164 : ArcInput := {c:={cm:=1459140974599489/10000000000000000, cl:=1743069594686877/250000000000000, rm:=3/160000, rl:=9/32000, wa:=99/80000, wb:=1/800, wc:=199/160000, b00:=68934841439172576897863/125000000000000000000000, b01:=204018306364017347802021/500000000000000000000000, b10:=-257682561101874553871141/31250000000000000000000, b11:=-10387260006033078632153021/500000000000000000000000}, dm:=5699231359179/500000000000000000, dl:=158315224167501/1000000000000000000, vl:=17589059099337860829621/500000000000000000000000, vh:=35355339059327376220043/1000000000000000000000000, ql:=193098276237/1000000000000, qh:=194592002537/1000000000000, cutoff:=21, leaves:=[⟨110547359937903165779957/1000000000000000000000000,118829298526756620477929/1000000000000000000000000,23⟩, ⟨118829298526756620477929/1000000000000000000000000,63555599508918873492643/500000000000000000000000,21⟩, ⟨63555599508918873492643/500000000000000000000000,135393099508918873492643/1000000000000000000000000,19⟩, ⟨135393099508918873492643/1000000000000000000000000,5747/40000,17⟩]}

private def datum165 : ArcInput := {c:={cm:=182420745522961/1250000000000000, cl:=278903297745663/40000000000000, rm:=3/160000, rl:=9/32000, wa:=1/800, wb:=101/80000, wc:=201/160000, b00:=551539965609723741300083/1000000000000000000000000, b01:=408137019347466753744729/1000000000000000000000000, b10:=-8250475186788900591026619/1000000000000000000000000, b11:=-5196505944423519583780799/250000000000000000000000}, dm:=11398395347289/1000000000000000000, dl:=15834015495331/100000000000000000, vl:=17677669529663688110021/500000000000000000000000, vh:=8882919002219934685607/250000000000000000000000, ql:=96531697271/500000000000, qh:=48639410113/250000000000, cutoff:=21, leaves:=[⟨27598380503535443064393/250000000000000000000000,237427840176092312633/2000000000000000000000,23⟩, ⟨237427840176092312633/2000000000000000000000,127034280058697437544333/1000000000000000000000000,21⟩, ⟨127034280058697437544333/1000000000000000000000000,67677320014674359386083/500000000000000000000000,19⟩, ⟨67677320014674359386083/500000000000000000000000,5747/40000,17⟩]}

private def datum166 : ArcInput := {c:={cm:=3648977378755127/25000000000000000, cl:=871610818776011/125000000000000, rm:=3/160000, rl:=9/32000, wa:=101/80000, wb:=51/40000, wc:=203/160000, b00:=275800600028763844597009/500000000000000000000000, b01:=25514841578276267920129/62500000000000000000000, b10:=-4127555441277917505322177/500000000000000000000000, b11:=-20797535635632540894431109/1000000000000000000000000}, dm:=11398327987393/1000000000000000000, dl:=158365091870917/1000000000000000000, vl:=35531676008879738742427/1000000000000000000000000, vh:=35707142142714249989997/1000000000000000000000000, ql:=193028508929/1000000000000, qh:=97261637351/500000000000, cutoff:=21, leaves:=[⟨110240554679503437010003/1000000000000000000000000,118599194591179943358701/1000000000000000000000000,23⟩, ⟨118599194591179943358701/1000000000000000000000000,63478898197059981119567/500000000000000000000000,21⟩, ⟨63478898197059981119567/500000000000000000000000,135316398197059981119567/1000000000000000000000000,19⟩, ⟨135316398197059981119567/1000000000000000000000000,5747/40000,17⟩]}

private def datum167 : ArcInput := {c:={cm:=912384960346517/6250000000000000, cl:=6973190698452903/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=51/40000, wb:=103/80000, wc:=41/32000, b00:=551662434847076219531337/1000000000000000000000000, b01:=408337950462785975545529/1000000000000000000000000, b10:=-8259749043726849373841203/1000000000000000000000000, b11:=-20809055592756306817870713/1000000000000000000000000}, dm:=2849565159539/250000000000000000, dl:=39597508725989/250000000000000000, vl:=8926785535678562497499/250000000000000000000000, vh:=35881750236018309367511/1000000000000000000000000, ql:=964968097/5000000000, qh:=194488905287/1000000000000, cutoff:=21, leaves:=[⟨110088445158786254632489/1000000000000000000000000,118485112454755214991527/1000000000000000000000000,23⟩, ⟨118485112454755214991527/1000000000000000000000000,63440870818251738330509/500000000000000000000000,21⟩, ⟨63440870818251738330509/500000000000000000000000,135278370818251738330509/1000000000000000000000000,19⟩, ⟨135278370818251738330509/1000000000000000000000000,5747/40000,17⟩]}

private def datum168 : ArcInput := {c:={cm:=116803273547251/800000000000000, cl:=6973494888382011/1000000000000000, rm:=3/160000, rl:=9/32000, wa:=103/80000, wb:=13/10000, wc:=207/160000, b00:=137930917492167481669907/250000000000000000000000, b01:=204219237499231521991607/500000000000000000000000, b10:=-8264389671470378510526779/1000000000000000000000000, b11:=-20820583655947586392044259/1000000000000000000000000}, dm:=5699096649759/500000000000000000, dl:=79207492026993/500000000000000000, vl:=3588175023601830936751/100000000000000000000000, vh:=36055512754639892931193/1000000000000000000000000, ql:=192958725953/1000000000000, qh:=12153408263/62500000000, cutoff:=21, leaves:=[⟨109937180986124339068807/1000000000000000000000000,118371664329373716959211/1000000000000000000000000,23⟩, ⟨118371664329373716959211/1000000000000000000000000,126806109552915811306141/1000000000000000000000000,21⟩, ⟨126806109552915811306141/1000000000000000000000000,13524055477645790565307/100000000000000000000000,19⟩, ⟨13524055477645790565307/100000000000000000000000,5747/40000,17⟩]}

private def dataTable : Fin 169 → ArcInput := ![datum000, datum001, datum002, datum003, datum004, datum005, datum006, datum007, datum008, datum009, datum010, datum011, datum012, datum013, datum014, datum015, datum016, datum017, datum018, datum019, datum020, datum021, datum022, datum023, datum024, datum025, datum026, datum027, datum028, datum029, datum030, datum031, datum032, datum033, datum034, datum035, datum036, datum037, datum038, datum039, datum040, datum041, datum042, datum043, datum044, datum045, datum046, datum047, datum048, datum049, datum050, datum051, datum052, datum053, datum054, datum055, datum056, datum057, datum058, datum059, datum060, datum061, datum062, datum063, datum064, datum065, datum066, datum067, datum068, datum069, datum070, datum071, datum072, datum073, datum074, datum075, datum076, datum077, datum078, datum079, datum080, datum081, datum082, datum083, datum084, datum085, datum086, datum087, datum088, datum089, datum090, datum091, datum092, datum093, datum094, datum095, datum096, datum097, datum098, datum099, datum100, datum101, datum102, datum103, datum104, datum105, datum106, datum107, datum108, datum109, datum110, datum111, datum112, datum113, datum114, datum115, datum116, datum117, datum118, datum119, datum120, datum121, datum122, datum123, datum124, datum125, datum126, datum127, datum128, datum129, datum130, datum131, datum132, datum133, datum134, datum135, datum136, datum137, datum138, datum139, datum140, datum141, datum142, datum143, datum144, datum145, datum146, datum147, datum148, datum149, datum150, datum151, datum152, datum153, datum154, datum155, datum156, datum157, datum158, datum159, datum160, datum161, datum162, datum163, datum164, datum165, datum166, datum167, datum168]

private def dataAt (i : ℕ) : ArcInput := dataTable ⟨i % 169, Nat.mod_lt _ (by decide)⟩
private def gridQ (i : ℕ) : ℚ := if hi : i < 169 then (dataTable ⟨i,hi⟩).c.wa else 13/10000
private def gridReal (i : ℕ) : ℝ := gridQ i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem grid_steps_checked : ∀ i : Fin 169, gridQ i ≤ gridQ (i.val+1) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem grid_links_checked : ∀ i : Fin 169,
    (dataAt i).c.wa = gridQ i ∧ (dataAt i).c.wb = gridQ (i.val+1) := by decide +kernel

private theorem grid_monotone : Monotone gridReal := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < 169
  · change (gridQ i : ℝ) ≤ (gridQ (i+1) : ℝ)
    exact_mod_cast grid_steps_checked ⟨i,hi⟩
  · have hi' : ¬ i+1 < 169 := by omega
    simp [gridReal,gridQ,hi,hi']

private theorem grid_links_real (i : ℕ) (hi : i ≤ 168) :
    ((dataAt i).c.wa : ℝ) = gridReal i ∧ ((dataAt i).c.wb : ℝ) = gridReal (i+1) := by
  have hh := grid_links_checked ⟨i,by omega⟩
  constructor
  · change ((dataAt i).c.wa : ℝ) = (gridQ i : ℝ)
    exact_mod_cast hh.1
  · change ((dataAt i).c.wb : ℝ) = (gridQ (i+1) : ℝ)
    exact_mod_cast hh.2

set_option maxHeartbeats 3000000 in
private theorem fixed_arc_from_data
    (hdata : ∀ i : Fin 169, (dataTable i).check)
    (hadj : ∀ i : Fin 168, AdjacentCheck (dataTable i.castSucc).c (dataTable i.succ).c) :
    FivePointMonotone.PhaseDiagram.Domain.n04Spec := by
  intro s l hcrit
  refine physical_arc_of_cover 168 gridReal dataAt (grid_monotone.monotoneOn _) grid_links_real
    ?_ ?_ (by norm_num [gridReal,gridQ,dataTable,datum000])
    (by norm_num [gridReal,gridQ]) s l (18/100) hcrit ?_ ?_ ?_ ?_
  · intro i hi
    have hi' : i < 169 := by omega
    simpa only [dataAt,Nat.mod_eq_of_lt hi'] using hdata ⟨i,hi'⟩
  · intro i hi
    have hi' : i < 169 := by omega
    have hj' : i+1 < 169 := by omega
    simpa only [dataAt,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj',Fin.castSucc_mk,Fin.succ_mk]
      using hadj ⟨i,hi⟩
  · exact hcrit.1.2.trans (by norm_num)
  · constructor
    · exact le_trans (by norm_num [dataAt,dataTable,datum000]) hcrit.1.1
    · exact hcrit.1.2.trans (by norm_num [dataAt,dataTable,datum000])
  · constructor
    · exact le_trans (by norm_num [dataAt,dataTable,datum000]) hcrit.2.1.1
    · exact hcrit.2.1.2.trans (by norm_num [dataAt,dataTable,datum000])
  · intro m l hr
    have hw : gridReal 169 ∈ Icc ((dataAt 168).c.wa : ℝ) ((dataAt 168).c.wb : ℝ) := by
      norm_num [gridReal,gridQ,dataAt,dataTable,datum168]
    have hm := (hr.point _ hw).1.1
    have hs : Real.sqrt (gridReal 169) ∈ Icc (datum168.vl : ℝ) (datum168.vh : ℝ) := by
      apply sqrt_interval _ _ _ _ hw
      · norm_num [datum168]
      · norm_num [datum168]
      · norm_num [dataAt,dataTable,datum168]
      · norm_num [dataAt,dataTable,datum168]
    have ht : (18/100 : ℝ) ≤ ((dataAt 168).c.cm : ℝ)-(dataAt 168).c.rm+datum168.vl := by
      norm_num [dataAt,dataTable,datum168]
    exact ht.trans (add_le_add hm hs.1)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum000_checked : datum000.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum001_checked : datum001.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum002_checked : datum002.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum003_checked : datum003.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum004_checked : datum004.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum005_checked : datum005.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum006_checked : datum006.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum007_checked : datum007.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum008_checked : datum008.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum009_checked : datum009.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum010_checked : datum010.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum011_checked : datum011.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum012_checked : datum012.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum013_checked : datum013.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum014_checked : datum014.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum015_checked : datum015.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum016_checked : datum016.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum017_checked : datum017.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum018_checked : datum018.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum019_checked : datum019.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum020_checked : datum020.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum021_checked : datum021.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum022_checked : datum022.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum023_checked : datum023.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum024_checked : datum024.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum025_checked : datum025.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum026_checked : datum026.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum027_checked : datum027.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum028_checked : datum028.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum029_checked : datum029.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum030_checked : datum030.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum031_checked : datum031.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum032_checked : datum032.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum033_checked : datum033.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum034_checked : datum034.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum035_checked : datum035.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum036_checked : datum036.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum037_checked : datum037.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum038_checked : datum038.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum039_checked : datum039.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum040_checked : datum040.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum041_checked : datum041.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum042_checked : datum042.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum043_checked : datum043.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum044_checked : datum044.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum045_checked : datum045.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum046_checked : datum046.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum047_checked : datum047.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum048_checked : datum048.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum049_checked : datum049.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum050_checked : datum050.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum051_checked : datum051.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum052_checked : datum052.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum053_checked : datum053.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum054_checked : datum054.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum055_checked : datum055.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum056_checked : datum056.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum057_checked : datum057.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum058_checked : datum058.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum059_checked : datum059.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum060_checked : datum060.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum061_checked : datum061.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum062_checked : datum062.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum063_checked : datum063.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum064_checked : datum064.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum065_checked : datum065.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum066_checked : datum066.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum067_checked : datum067.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum068_checked : datum068.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum069_checked : datum069.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum070_checked : datum070.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum071_checked : datum071.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum072_checked : datum072.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum073_checked : datum073.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum074_checked : datum074.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum075_checked : datum075.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum076_checked : datum076.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum077_checked : datum077.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum078_checked : datum078.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum079_checked : datum079.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum080_checked : datum080.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum081_checked : datum081.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum082_checked : datum082.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum083_checked : datum083.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum084_checked : datum084.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum085_checked : datum085.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum086_checked : datum086.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum087_checked : datum087.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum088_checked : datum088.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum089_checked : datum089.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum090_checked : datum090.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum091_checked : datum091.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum092_checked : datum092.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum093_checked : datum093.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum094_checked : datum094.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum095_checked : datum095.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum096_checked : datum096.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum097_checked : datum097.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum098_checked : datum098.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum099_checked : datum099.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum100_checked : datum100.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum101_checked : datum101.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum102_checked : datum102.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum103_checked : datum103.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum104_checked : datum104.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum105_checked : datum105.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum106_checked : datum106.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum107_checked : datum107.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum108_checked : datum108.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum109_checked : datum109.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum110_checked : datum110.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum111_checked : datum111.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum112_checked : datum112.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum113_checked : datum113.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum114_checked : datum114.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum115_checked : datum115.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum116_checked : datum116.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum117_checked : datum117.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum118_checked : datum118.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum119_checked : datum119.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum120_checked : datum120.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum121_checked : datum121.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum122_checked : datum122.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum123_checked : datum123.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum124_checked : datum124.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum125_checked : datum125.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum126_checked : datum126.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum127_checked : datum127.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum128_checked : datum128.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum129_checked : datum129.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum130_checked : datum130.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum131_checked : datum131.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum132_checked : datum132.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum133_checked : datum133.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum134_checked : datum134.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum135_checked : datum135.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum136_checked : datum136.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum137_checked : datum137.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum138_checked : datum138.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum139_checked : datum139.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum140_checked : datum140.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum141_checked : datum141.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum142_checked : datum142.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum143_checked : datum143.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum144_checked : datum144.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum145_checked : datum145.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum146_checked : datum146.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum147_checked : datum147.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum148_checked : datum148.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum149_checked : datum149.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum150_checked : datum150.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum151_checked : datum151.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum152_checked : datum152.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum153_checked : datum153.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum154_checked : datum154.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum155_checked : datum155.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum156_checked : datum156.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum157_checked : datum157.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum158_checked : datum158.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum159_checked : datum159.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum160_checked : datum160.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum161_checked : datum161.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum162_checked : datum162.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum163_checked : datum163.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum164_checked : datum164.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum165_checked : datum165.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum166_checked : datum166.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum167_checked : datum167.check := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
private theorem datum168_checked : datum168.check := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent000_checked : AdjacentCheck datum000.c datum001.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent001_checked : AdjacentCheck datum001.c datum002.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent002_checked : AdjacentCheck datum002.c datum003.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent003_checked : AdjacentCheck datum003.c datum004.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent004_checked : AdjacentCheck datum004.c datum005.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent005_checked : AdjacentCheck datum005.c datum006.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent006_checked : AdjacentCheck datum006.c datum007.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent007_checked : AdjacentCheck datum007.c datum008.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent008_checked : AdjacentCheck datum008.c datum009.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent009_checked : AdjacentCheck datum009.c datum010.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent010_checked : AdjacentCheck datum010.c datum011.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent011_checked : AdjacentCheck datum011.c datum012.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent012_checked : AdjacentCheck datum012.c datum013.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent013_checked : AdjacentCheck datum013.c datum014.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent014_checked : AdjacentCheck datum014.c datum015.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent015_checked : AdjacentCheck datum015.c datum016.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent016_checked : AdjacentCheck datum016.c datum017.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent017_checked : AdjacentCheck datum017.c datum018.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent018_checked : AdjacentCheck datum018.c datum019.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent019_checked : AdjacentCheck datum019.c datum020.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent020_checked : AdjacentCheck datum020.c datum021.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent021_checked : AdjacentCheck datum021.c datum022.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent022_checked : AdjacentCheck datum022.c datum023.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent023_checked : AdjacentCheck datum023.c datum024.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent024_checked : AdjacentCheck datum024.c datum025.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent025_checked : AdjacentCheck datum025.c datum026.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent026_checked : AdjacentCheck datum026.c datum027.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent027_checked : AdjacentCheck datum027.c datum028.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent028_checked : AdjacentCheck datum028.c datum029.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent029_checked : AdjacentCheck datum029.c datum030.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent030_checked : AdjacentCheck datum030.c datum031.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent031_checked : AdjacentCheck datum031.c datum032.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent032_checked : AdjacentCheck datum032.c datum033.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent033_checked : AdjacentCheck datum033.c datum034.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent034_checked : AdjacentCheck datum034.c datum035.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent035_checked : AdjacentCheck datum035.c datum036.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent036_checked : AdjacentCheck datum036.c datum037.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent037_checked : AdjacentCheck datum037.c datum038.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent038_checked : AdjacentCheck datum038.c datum039.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent039_checked : AdjacentCheck datum039.c datum040.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent040_checked : AdjacentCheck datum040.c datum041.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent041_checked : AdjacentCheck datum041.c datum042.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent042_checked : AdjacentCheck datum042.c datum043.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent043_checked : AdjacentCheck datum043.c datum044.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent044_checked : AdjacentCheck datum044.c datum045.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent045_checked : AdjacentCheck datum045.c datum046.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent046_checked : AdjacentCheck datum046.c datum047.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent047_checked : AdjacentCheck datum047.c datum048.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent048_checked : AdjacentCheck datum048.c datum049.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent049_checked : AdjacentCheck datum049.c datum050.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent050_checked : AdjacentCheck datum050.c datum051.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent051_checked : AdjacentCheck datum051.c datum052.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent052_checked : AdjacentCheck datum052.c datum053.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent053_checked : AdjacentCheck datum053.c datum054.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent054_checked : AdjacentCheck datum054.c datum055.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent055_checked : AdjacentCheck datum055.c datum056.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent056_checked : AdjacentCheck datum056.c datum057.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent057_checked : AdjacentCheck datum057.c datum058.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent058_checked : AdjacentCheck datum058.c datum059.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent059_checked : AdjacentCheck datum059.c datum060.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent060_checked : AdjacentCheck datum060.c datum061.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent061_checked : AdjacentCheck datum061.c datum062.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent062_checked : AdjacentCheck datum062.c datum063.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent063_checked : AdjacentCheck datum063.c datum064.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent064_checked : AdjacentCheck datum064.c datum065.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent065_checked : AdjacentCheck datum065.c datum066.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent066_checked : AdjacentCheck datum066.c datum067.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent067_checked : AdjacentCheck datum067.c datum068.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent068_checked : AdjacentCheck datum068.c datum069.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent069_checked : AdjacentCheck datum069.c datum070.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent070_checked : AdjacentCheck datum070.c datum071.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent071_checked : AdjacentCheck datum071.c datum072.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent072_checked : AdjacentCheck datum072.c datum073.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent073_checked : AdjacentCheck datum073.c datum074.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent074_checked : AdjacentCheck datum074.c datum075.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent075_checked : AdjacentCheck datum075.c datum076.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent076_checked : AdjacentCheck datum076.c datum077.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent077_checked : AdjacentCheck datum077.c datum078.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent078_checked : AdjacentCheck datum078.c datum079.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent079_checked : AdjacentCheck datum079.c datum080.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent080_checked : AdjacentCheck datum080.c datum081.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent081_checked : AdjacentCheck datum081.c datum082.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent082_checked : AdjacentCheck datum082.c datum083.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent083_checked : AdjacentCheck datum083.c datum084.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent084_checked : AdjacentCheck datum084.c datum085.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent085_checked : AdjacentCheck datum085.c datum086.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent086_checked : AdjacentCheck datum086.c datum087.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent087_checked : AdjacentCheck datum087.c datum088.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent088_checked : AdjacentCheck datum088.c datum089.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent089_checked : AdjacentCheck datum089.c datum090.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent090_checked : AdjacentCheck datum090.c datum091.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent091_checked : AdjacentCheck datum091.c datum092.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent092_checked : AdjacentCheck datum092.c datum093.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent093_checked : AdjacentCheck datum093.c datum094.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent094_checked : AdjacentCheck datum094.c datum095.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent095_checked : AdjacentCheck datum095.c datum096.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent096_checked : AdjacentCheck datum096.c datum097.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent097_checked : AdjacentCheck datum097.c datum098.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent098_checked : AdjacentCheck datum098.c datum099.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent099_checked : AdjacentCheck datum099.c datum100.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent100_checked : AdjacentCheck datum100.c datum101.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent101_checked : AdjacentCheck datum101.c datum102.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent102_checked : AdjacentCheck datum102.c datum103.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent103_checked : AdjacentCheck datum103.c datum104.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent104_checked : AdjacentCheck datum104.c datum105.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent105_checked : AdjacentCheck datum105.c datum106.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent106_checked : AdjacentCheck datum106.c datum107.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent107_checked : AdjacentCheck datum107.c datum108.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent108_checked : AdjacentCheck datum108.c datum109.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent109_checked : AdjacentCheck datum109.c datum110.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent110_checked : AdjacentCheck datum110.c datum111.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent111_checked : AdjacentCheck datum111.c datum112.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent112_checked : AdjacentCheck datum112.c datum113.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent113_checked : AdjacentCheck datum113.c datum114.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent114_checked : AdjacentCheck datum114.c datum115.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent115_checked : AdjacentCheck datum115.c datum116.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent116_checked : AdjacentCheck datum116.c datum117.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent117_checked : AdjacentCheck datum117.c datum118.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent118_checked : AdjacentCheck datum118.c datum119.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent119_checked : AdjacentCheck datum119.c datum120.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent120_checked : AdjacentCheck datum120.c datum121.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent121_checked : AdjacentCheck datum121.c datum122.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent122_checked : AdjacentCheck datum122.c datum123.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent123_checked : AdjacentCheck datum123.c datum124.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent124_checked : AdjacentCheck datum124.c datum125.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent125_checked : AdjacentCheck datum125.c datum126.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent126_checked : AdjacentCheck datum126.c datum127.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent127_checked : AdjacentCheck datum127.c datum128.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent128_checked : AdjacentCheck datum128.c datum129.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent129_checked : AdjacentCheck datum129.c datum130.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent130_checked : AdjacentCheck datum130.c datum131.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent131_checked : AdjacentCheck datum131.c datum132.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent132_checked : AdjacentCheck datum132.c datum133.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent133_checked : AdjacentCheck datum133.c datum134.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent134_checked : AdjacentCheck datum134.c datum135.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent135_checked : AdjacentCheck datum135.c datum136.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent136_checked : AdjacentCheck datum136.c datum137.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent137_checked : AdjacentCheck datum137.c datum138.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent138_checked : AdjacentCheck datum138.c datum139.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent139_checked : AdjacentCheck datum139.c datum140.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent140_checked : AdjacentCheck datum140.c datum141.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent141_checked : AdjacentCheck datum141.c datum142.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent142_checked : AdjacentCheck datum142.c datum143.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent143_checked : AdjacentCheck datum143.c datum144.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent144_checked : AdjacentCheck datum144.c datum145.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent145_checked : AdjacentCheck datum145.c datum146.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent146_checked : AdjacentCheck datum146.c datum147.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent147_checked : AdjacentCheck datum147.c datum148.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent148_checked : AdjacentCheck datum148.c datum149.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent149_checked : AdjacentCheck datum149.c datum150.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent150_checked : AdjacentCheck datum150.c datum151.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent151_checked : AdjacentCheck datum151.c datum152.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent152_checked : AdjacentCheck datum152.c datum153.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent153_checked : AdjacentCheck datum153.c datum154.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent154_checked : AdjacentCheck datum154.c datum155.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent155_checked : AdjacentCheck datum155.c datum156.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent156_checked : AdjacentCheck datum156.c datum157.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent157_checked : AdjacentCheck datum157.c datum158.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent158_checked : AdjacentCheck datum158.c datum159.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent159_checked : AdjacentCheck datum159.c datum160.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent160_checked : AdjacentCheck datum160.c datum161.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent161_checked : AdjacentCheck datum161.c datum162.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent162_checked : AdjacentCheck datum162.c datum163.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent163_checked : AdjacentCheck datum163.c datum164.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent164_checked : AdjacentCheck datum164.c datum165.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent165_checked : AdjacentCheck datum165.c datum166.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent166_checked : AdjacentCheck datum166.c datum167.c := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
private theorem adjacent167_checked : AdjacentCheck datum167.c datum168.c := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
private theorem dataTable_checked (i : Fin 169) : (dataTable i).check := by
  fin_cases i
  · exact datum000_checked
  · exact datum001_checked
  · exact datum002_checked
  · exact datum003_checked
  · exact datum004_checked
  · exact datum005_checked
  · exact datum006_checked
  · exact datum007_checked
  · exact datum008_checked
  · exact datum009_checked
  · exact datum010_checked
  · exact datum011_checked
  · exact datum012_checked
  · exact datum013_checked
  · exact datum014_checked
  · exact datum015_checked
  · exact datum016_checked
  · exact datum017_checked
  · exact datum018_checked
  · exact datum019_checked
  · exact datum020_checked
  · exact datum021_checked
  · exact datum022_checked
  · exact datum023_checked
  · exact datum024_checked
  · exact datum025_checked
  · exact datum026_checked
  · exact datum027_checked
  · exact datum028_checked
  · exact datum029_checked
  · exact datum030_checked
  · exact datum031_checked
  · exact datum032_checked
  · exact datum033_checked
  · exact datum034_checked
  · exact datum035_checked
  · exact datum036_checked
  · exact datum037_checked
  · exact datum038_checked
  · exact datum039_checked
  · exact datum040_checked
  · exact datum041_checked
  · exact datum042_checked
  · exact datum043_checked
  · exact datum044_checked
  · exact datum045_checked
  · exact datum046_checked
  · exact datum047_checked
  · exact datum048_checked
  · exact datum049_checked
  · exact datum050_checked
  · exact datum051_checked
  · exact datum052_checked
  · exact datum053_checked
  · exact datum054_checked
  · exact datum055_checked
  · exact datum056_checked
  · exact datum057_checked
  · exact datum058_checked
  · exact datum059_checked
  · exact datum060_checked
  · exact datum061_checked
  · exact datum062_checked
  · exact datum063_checked
  · exact datum064_checked
  · exact datum065_checked
  · exact datum066_checked
  · exact datum067_checked
  · exact datum068_checked
  · exact datum069_checked
  · exact datum070_checked
  · exact datum071_checked
  · exact datum072_checked
  · exact datum073_checked
  · exact datum074_checked
  · exact datum075_checked
  · exact datum076_checked
  · exact datum077_checked
  · exact datum078_checked
  · exact datum079_checked
  · exact datum080_checked
  · exact datum081_checked
  · exact datum082_checked
  · exact datum083_checked
  · exact datum084_checked
  · exact datum085_checked
  · exact datum086_checked
  · exact datum087_checked
  · exact datum088_checked
  · exact datum089_checked
  · exact datum090_checked
  · exact datum091_checked
  · exact datum092_checked
  · exact datum093_checked
  · exact datum094_checked
  · exact datum095_checked
  · exact datum096_checked
  · exact datum097_checked
  · exact datum098_checked
  · exact datum099_checked
  · exact datum100_checked
  · exact datum101_checked
  · exact datum102_checked
  · exact datum103_checked
  · exact datum104_checked
  · exact datum105_checked
  · exact datum106_checked
  · exact datum107_checked
  · exact datum108_checked
  · exact datum109_checked
  · exact datum110_checked
  · exact datum111_checked
  · exact datum112_checked
  · exact datum113_checked
  · exact datum114_checked
  · exact datum115_checked
  · exact datum116_checked
  · exact datum117_checked
  · exact datum118_checked
  · exact datum119_checked
  · exact datum120_checked
  · exact datum121_checked
  · exact datum122_checked
  · exact datum123_checked
  · exact datum124_checked
  · exact datum125_checked
  · exact datum126_checked
  · exact datum127_checked
  · exact datum128_checked
  · exact datum129_checked
  · exact datum130_checked
  · exact datum131_checked
  · exact datum132_checked
  · exact datum133_checked
  · exact datum134_checked
  · exact datum135_checked
  · exact datum136_checked
  · exact datum137_checked
  · exact datum138_checked
  · exact datum139_checked
  · exact datum140_checked
  · exact datum141_checked
  · exact datum142_checked
  · exact datum143_checked
  · exact datum144_checked
  · exact datum145_checked
  · exact datum146_checked
  · exact datum147_checked
  · exact datum148_checked
  · exact datum149_checked
  · exact datum150_checked
  · exact datum151_checked
  · exact datum152_checked
  · exact datum153_checked
  · exact datum154_checked
  · exact datum155_checked
  · exact datum156_checked
  · exact datum157_checked
  · exact datum158_checked
  · exact datum159_checked
  · exact datum160_checked
  · exact datum161_checked
  · exact datum162_checked
  · exact datum163_checked
  · exact datum164_checked
  · exact datum165_checked
  · exact datum166_checked
  · exact datum167_checked
  · exact datum168_checked

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
private theorem adjacentTable_checked (i : Fin 168) : AdjacentCheck (dataTable i.castSucc).c (dataTable i.succ).c := by
  fin_cases i
  · exact adjacent000_checked
  · exact adjacent001_checked
  · exact adjacent002_checked
  · exact adjacent003_checked
  · exact adjacent004_checked
  · exact adjacent005_checked
  · exact adjacent006_checked
  · exact adjacent007_checked
  · exact adjacent008_checked
  · exact adjacent009_checked
  · exact adjacent010_checked
  · exact adjacent011_checked
  · exact adjacent012_checked
  · exact adjacent013_checked
  · exact adjacent014_checked
  · exact adjacent015_checked
  · exact adjacent016_checked
  · exact adjacent017_checked
  · exact adjacent018_checked
  · exact adjacent019_checked
  · exact adjacent020_checked
  · exact adjacent021_checked
  · exact adjacent022_checked
  · exact adjacent023_checked
  · exact adjacent024_checked
  · exact adjacent025_checked
  · exact adjacent026_checked
  · exact adjacent027_checked
  · exact adjacent028_checked
  · exact adjacent029_checked
  · exact adjacent030_checked
  · exact adjacent031_checked
  · exact adjacent032_checked
  · exact adjacent033_checked
  · exact adjacent034_checked
  · exact adjacent035_checked
  · exact adjacent036_checked
  · exact adjacent037_checked
  · exact adjacent038_checked
  · exact adjacent039_checked
  · exact adjacent040_checked
  · exact adjacent041_checked
  · exact adjacent042_checked
  · exact adjacent043_checked
  · exact adjacent044_checked
  · exact adjacent045_checked
  · exact adjacent046_checked
  · exact adjacent047_checked
  · exact adjacent048_checked
  · exact adjacent049_checked
  · exact adjacent050_checked
  · exact adjacent051_checked
  · exact adjacent052_checked
  · exact adjacent053_checked
  · exact adjacent054_checked
  · exact adjacent055_checked
  · exact adjacent056_checked
  · exact adjacent057_checked
  · exact adjacent058_checked
  · exact adjacent059_checked
  · exact adjacent060_checked
  · exact adjacent061_checked
  · exact adjacent062_checked
  · exact adjacent063_checked
  · exact adjacent064_checked
  · exact adjacent065_checked
  · exact adjacent066_checked
  · exact adjacent067_checked
  · exact adjacent068_checked
  · exact adjacent069_checked
  · exact adjacent070_checked
  · exact adjacent071_checked
  · exact adjacent072_checked
  · exact adjacent073_checked
  · exact adjacent074_checked
  · exact adjacent075_checked
  · exact adjacent076_checked
  · exact adjacent077_checked
  · exact adjacent078_checked
  · exact adjacent079_checked
  · exact adjacent080_checked
  · exact adjacent081_checked
  · exact adjacent082_checked
  · exact adjacent083_checked
  · exact adjacent084_checked
  · exact adjacent085_checked
  · exact adjacent086_checked
  · exact adjacent087_checked
  · exact adjacent088_checked
  · exact adjacent089_checked
  · exact adjacent090_checked
  · exact adjacent091_checked
  · exact adjacent092_checked
  · exact adjacent093_checked
  · exact adjacent094_checked
  · exact adjacent095_checked
  · exact adjacent096_checked
  · exact adjacent097_checked
  · exact adjacent098_checked
  · exact adjacent099_checked
  · exact adjacent100_checked
  · exact adjacent101_checked
  · exact adjacent102_checked
  · exact adjacent103_checked
  · exact adjacent104_checked
  · exact adjacent105_checked
  · exact adjacent106_checked
  · exact adjacent107_checked
  · exact adjacent108_checked
  · exact adjacent109_checked
  · exact adjacent110_checked
  · exact adjacent111_checked
  · exact adjacent112_checked
  · exact adjacent113_checked
  · exact adjacent114_checked
  · exact adjacent115_checked
  · exact adjacent116_checked
  · exact adjacent117_checked
  · exact adjacent118_checked
  · exact adjacent119_checked
  · exact adjacent120_checked
  · exact adjacent121_checked
  · exact adjacent122_checked
  · exact adjacent123_checked
  · exact adjacent124_checked
  · exact adjacent125_checked
  · exact adjacent126_checked
  · exact adjacent127_checked
  · exact adjacent128_checked
  · exact adjacent129_checked
  · exact adjacent130_checked
  · exact adjacent131_checked
  · exact adjacent132_checked
  · exact adjacent133_checked
  · exact adjacent134_checked
  · exact adjacent135_checked
  · exact adjacent136_checked
  · exact adjacent137_checked
  · exact adjacent138_checked
  · exact adjacent139_checked
  · exact adjacent140_checked
  · exact adjacent141_checked
  · exact adjacent142_checked
  · exact adjacent143_checked
  · exact adjacent144_checked
  · exact adjacent145_checked
  · exact adjacent146_checked
  · exact adjacent147_checked
  · exact adjacent148_checked
  · exact adjacent149_checked
  · exact adjacent150_checked
  · exact adjacent151_checked
  · exact adjacent152_checked
  · exact adjacent153_checked
  · exact adjacent154_checked
  · exact adjacent155_checked
  · exact adjacent156_checked
  · exact adjacent157_checked
  · exact adjacent158_checked
  · exact adjacent159_checked
  · exact adjacent160_checked
  · exact adjacent161_checked
  · exact adjacent162_checked
  · exact adjacent163_checked
  · exact adjacent164_checked
  · exact adjacent165_checked
  · exact adjacent166_checked
  · exact adjacent167_checked

private theorem closed_arc : FivePointMonotone.PhaseDiagram.Domain.n04Spec :=
  fixed_arc_from_data dataTable_checked adjacentTable_checked

end N04

theorem n04 : FivePointMonotone.PhaseDiagram.Domain.n04Spec := N04.closed_arc

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain

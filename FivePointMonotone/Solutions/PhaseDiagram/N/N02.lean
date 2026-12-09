import FivePointMonotone.TaskStatements.PhaseDiagram.Phases
import FivePointMonotone.Solutions.Foundation.F10
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions

namespace FivePointMonotone.Solutions.PhaseDiagram.N

open FivePointMonotone.Foundation FivePointMonotone.Solutions.Foundation
open FivePointMonotone.PhaseDiagram.Phases
open Set Filter FormalMultilinearSeries
open scoped ContDiff ENNReal NNReal

/-- The right-hand Taylor expansion at zero gives analyticity at every point of (0, 1).
Convergence at a larger argument puts the point strictly inside the convergence ball. -/
private lemma analytic_of_weak {f : ℝ → ℝ} (hf : WeakAnalytic f) :
    AnalyticOnNhd ℝ f (Ioo 0 1) := by
  let c := fun n : ℕ => deriv^[n] f 0 / (n.factorial : ℝ)
  have hs (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasSum (fun n => c n * x ^ n) (f x) := by
    simpa only [c, sub_zero] using f9.atCenter f hf 0 x (by norm_num) hx.1.le hx.2
  let p := ofScalars ℝ c
  intro x hx
  obtain ⟨r, hxr, hr⟩ := exists_between hx.2
  have hr₀ := hx.1.trans hxr
  have hrad : (‖r‖₊ : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable
    simpa only [p, ofScalars_norm, coe_nnNorm, Real.norm_eq_abs, abs_mul, abs_pow] using
      (hs r ⟨hr₀, hr⟩).summable.abs
  have hmem : x ∈ Metric.eball (0 : ℝ) p.radius := by
    rw [mem_eball_zero_iff]
    apply lt_of_lt_of_le _ hrad
    apply ENNReal.coe_lt_coe.mpr
    rwa [← NNReal.coe_lt_coe, coe_nnNorm, coe_nnNorm,
      Real.norm_of_nonneg hx.1.le, Real.norm_of_nonneg hr₀.le]
  apply (p.analyticOnNhd x hmem).congr
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  change ofScalarsSum c y = f y
  rw [ofScalars_sum_eq]
  exact (hs y hy).tsum_eq

private lemma scaled_deriv {V : ℝ → ℝ} (hv : PositiveHalfline V) (n : ℕ)
    {b t : ℝ} (ht : 0 < b - b * t) :
    deriv^[n] (fun z => V (b - b * z)) t =
      b ^ n * ((-1 : ℝ) ^ n * deriv^[n] V (b - b * t)) := by
  rw [deriv_affine_pullback isOpen_Ioi hv.1 b n t ht, ← mul_neg_one b, mul_pow, mul_assoc]

/-- Any positive scale brings complete monotonicity into the interval used by F-9. -/
private lemma scaled_weak {V : ℝ → ℝ} (hv : PositiveHalfline V) {b : ℝ} (hb : 0 < b) :
    WeakAnalytic (fun z => V (b - b * z)) := by
  let u := fun z : ℝ => b - b * z
  have hu : MapsTo u physicalInterval (Ioi 0) :=
    fun _ hz => sub_pos.mpr (mul_lt_of_lt_one_right hb hz.2)
  have hi : MapsTo u interiorInterval (Ioi 0) := hu.mono_left Ioo_subset_Ico_self
  have hc : ContDiff ℝ ∞ u := by unfold u; fun_prop
  refine ⟨hv.1.continuousOn.comp hc.continuous.continuousOn hu,
    hv.1.comp hc.contDiffOn hi, ?_⟩
  intro n t ht
  rw [scaled_deriv hv n (hi ht)]
  exact mul_nonneg (pow_nonneg hb.le _) (hv.2.1 n _ (hi ht))

theorem n02 : n02Spec := by
  intro V hv
  constructor
  · intro t ht
    have hs : 0 < 2 - 2 * t := by linarith [show t < 1 from ht]
    obtain ⟨b, hb⟩ := exists_gt (2 - 2 * t)
    have hb₀ := hs.trans hb
    -- In these coordinates the desired argument lies strictly between zero and one.
    let z := fun x : ℝ => (b - (2 - 2 * x)) / b
    have hz : z t ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr hb) hb₀, (div_lt_one hb₀).mpr (sub_lt_self _ hs)⟩
    have ha : AnalyticAt ℝ z t := by unfold z; fun_prop
    have h := (analytic_of_weak (scaled_weak hv hb₀) _ hz).comp ha
    simp only [Function.comp_def, z, mul_div_cancel₀ _ hb₀.ne', sub_sub_cancel] at h
    exact h
  · intro t ht
    have hs : 0 < 2 - 2 * t := by linarith
    have hp (n : ℕ) (hn : 0 < n) : 0 < deriv^[n] (pullbackPotential V) t := by
      unfold pullbackPotential
      rw [scaled_deriv hv n hs]
      exact mul_pos (by positivity) (f10.strictDerivatives V hv n _ hn hs)
    exact ⟨hp 1 (by decide), hp 2 (by decide), hp 3 (by decide)⟩

end FivePointMonotone.Solutions.PhaseDiagram.N

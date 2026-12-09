import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Area of a strip between two affine graphs

The strip is open at the lower horizontal edge. Adjacent strips thus
have disjoint interiors and do not share their horizontal boundary.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N16
open MeasureTheory Set
open scoped ENNReal

noncomputable def line (b₀ b₁ x₀ x₁ b : ℝ) := x₀ + ((b-b₀)/(b₁-b₀)) * (x₁-x₀)

noncomputable def trap (b₀ b₁ x₀ x₁ y₀ y₁ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Ioc b₀ b₁ ∧ p.1 ∈ Icc (line b₀ b₁ x₀ x₁ p.2) (line b₀ b₁ y₀ y₁ p.2)}

theorem measurableSet_trap (b₀ b₁ x₀ x₁ y₀ y₁ : ℝ) :
    MeasurableSet (trap b₀ b₁ x₀ x₁ y₀ y₁) := by
  unfold trap line
  exact (measurable_snd measurableSet_Ioc).inter
    ((measurableSet_le (by fun_prop) measurable_fst).inter
      (measurableSet_le measurable_fst (by fun_prop)))

private theorem line_int {b₀ b₁ : ℝ} (hb : b₀ < b₁) (x₀ x₁ : ℝ) :
    (∫ b in b₀..b₁, line b₀ b₁ x₀ x₁ b) = (b₁-b₀)*(x₀+x₁)/2 := by
  have h : Continuous (fun b : ℝ => (b-b₀)/(b₁-b₀)*(x₁-x₀)) := by fun_prop
  unfold line
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (h.intervalIntegrable _ _), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_div, intervalIntegral.integral_sub (f := fun t : ℝ => t)
        (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  field_simp [(sub_pos.mpr hb).ne']
  ring

theorem volume_trap {b₀ b₁ x₀ x₁ y₀ y₁ : ℝ} (hb : b₀ < b₁) (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁) :
    volume (trap b₀ b₁ x₀ x₁ y₀ y₁) =
      ENNReal.ofReal ((b₁-b₀)*((y₀-x₀)+(y₁-x₁))/2) := by
  let x := line b₀ b₁ x₀ x₁
  let y := line b₀ b₁ y₀ y₁
  have hx : Continuous x := by unfold x line; fun_prop
  have hy : Continuous y := by unfold y line; fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (Ioc b₀ b₁)] fun b => y b - x b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with b h
    have ht := div_nonneg (sub_nonneg.mpr h.1.le) (sub_nonneg.mpr hb.le)
    have ht' : (b-b₀)/(b₁-b₀) ≤ 1 := (div_le_one (sub_pos.mpr hb)).mpr (by linarith [h.2])
    change 0 ≤ y b - x b
    unfold y x line
    linarith only [mul_nonneg ht (sub_nonneg.mpr h₁),
      mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h₀)]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurableSet_trap ..)]
  calc
    _ = ∫⁻ b, (Ioc b₀ b₁).indicator (fun c => ENNReal.ofReal (y c - x c)) b := by
      apply lintegral_congr
      intro b
      by_cases h : b ∈ Ioc b₀ b₁
      · rw [indicator_of_mem h]
        have hs : (fun a => (a,b)) ⁻¹' trap b₀ b₁ x₀ x₁ y₀ y₁ = Icc (x b) (y b) := by
          ext a
          exact and_iff_right h
        rw [hs, Real.volume_Icc]
      · rw [indicator_of_notMem h]
        have hs : (fun a => (a,b)) ⁻¹' trap b₀ b₁ x₀ x₁ y₀ y₁ = ∅ := by
          ext a
          exact iff_of_false (fun h' => h h'.1) (notMem_empty _)
        rw [hs, measure_empty]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal
        (f := fun b => y b - x b) (hy.sub hx).integrableOn_Ioc hn, ← intervalIntegral.integral_of_le hb.le,
        intervalIntegral.integral_sub (hy.intervalIntegrable _ _) (hx.intervalIntegrable _ _)]
      unfold x y
      rw [line_int hb, line_int hb]
      congr 1
      ring

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N16

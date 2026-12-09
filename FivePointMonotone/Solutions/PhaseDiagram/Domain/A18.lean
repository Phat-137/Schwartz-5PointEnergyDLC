import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

open scoped Topology ENNReal BoundedContinuousFunction
open Set Filter MeasureTheory TopologicalSpace

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone.PhaseDiagram.Domain
noncomputable section
namespace A18

def spectrumMass (nu : Measure ℝ) : ℝ := ∫ l, l ∂nu

def normalizedSpectrum (nu : Measure ℝ) : Measure ℝ :=
  (ENNReal.ofReal (spectrumMass nu))⁻¹ • nu.withDensity ENNReal.ofReal

lemma spectrum_nonneg_ae {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) : ∀ᵐ l ∂nu, 0 ≤ l := by
  rw [ae_iff]
  simpa only [not_le, Iio_def] using hs.1

lemma spectrum_id_integrable {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) : Integrable (fun l : ℝ => l) nu := by
  simpa [gaussian] using hs.2.2.1 0 (by norm_num) 1

lemma spectrumMass_pos {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) : 0 < spectrumMass nu := by
  apply (integral_pos_iff_support_of_nonneg_ae (spectrum_nonneg_ae hs)
    (spectrum_id_integrable hs)).mpr
  apply lt_of_lt_of_le (pos_iff_ne_zero.mpr hs.2.1)
  exact measure_mono (fun l hl => ne_of_gt hl)

lemma normalizedSpectrum_probability {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) : IsProbabilityMeasure (normalizedSpectrum nu) := by
  constructor
  unfold normalizedSpectrum
  rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (spectrum_id_integrable hs) (spectrum_nonneg_ae hs)]
  exact ENNReal.inv_mul_cancel ((ENNReal.ofReal_pos.mpr (spectrumMass_pos hs)).ne')
    ENNReal.ofReal_ne_top

lemma normalizedSpectrum_nonnegative {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) : normalizedSpectrum nu (Iio 0) = 0 := by
  unfold normalizedSpectrum
  rw [smul_apply, withDensity_absolutelyContinuous nu ENNReal.ofReal hs.1]
  simp

lemma normalizedSpectrum_integrable_iff {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) (f : ℝ → ℝ) :
    Integrable f (normalizedSpectrum nu) ↔ Integrable (fun l => l * f l) nu := by
  unfold normalizedSpectrum
  rw [integrable_smul_measure
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr ((ENNReal.ofReal_pos.mpr (spectrumMass_pos hs)).ne')),
    integrable_withDensity_iff_integrable_smul' ENNReal.measurable_ofReal
      (Eventually.of_forall fun l => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [spectrum_nonneg_ae hs] with l hl
  simp [ENNReal.toReal_ofReal hl]

lemma normalizedSpectrum_integral {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) (f : ℝ → ℝ) :
    (∫ l, f l ∂normalizedSpectrum nu) = (spectrumMass nu)⁻¹ * ∫ l, l * f l ∂nu := by
  unfold normalizedSpectrum
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (spectrumMass_pos hs).le,
    integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
      (Eventually.of_forall fun l => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards [spectrum_nonneg_ae hs] with l hl
  simp [ENNReal.toReal_ofReal hl]

lemma normalizedSpectrum_moment_integrable {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {t : ℝ} (ht : t < 1) (n : ℕ) :
    Integrable (fun l => l^n * gaussian l t) (normalizedSpectrum nu) := by
  rw [normalizedSpectrum_integrable_iff hs]
  simpa only [pow_succ', mul_assoc] using hs.2.2.1 t ht (n+1)

lemma normalizedSpectrum_exp_integrable {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {t : ℝ} (ht : t < 1) :
    Integrable (fun l => gaussian l t) (normalizedSpectrum nu) := by
  simpa using normalizedSpectrum_moment_integrable hs ht 0

lemma spectral_moment_hasDerivAt {mu : Measure ℝ}
    (hnonneg : ∀ᵐ l ∂mu, 0 ≤ l)
    (hint : ∀ x < 1, ∀ n : ℕ, Integrable (fun l => l^n * gaussian l x) mu)
    {t : ℝ} (ht : t < 1) (n : ℕ) :
    HasDerivAt (fun x => ∫ l, l^n * gaussian l x ∂mu)
      (∫ l, l^(n+1) * gaussian l t ∂mu) t := by
  let u := (t+1)/2
  have htu : t < u := by dsimp [u]; linarith
  have hu : u < 1 := by dsimp [u]; linarith
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Iio u) (bound := fun l => l^(n+1) * gaussian l u)
    (F' := fun x l => l^(n+1) * gaussian l x)
    (Iio_mem_nhds htu) _ (hint t ht n) _ _ (hint u hu (n+1)) _).2
  · exact Eventually.of_forall fun x => by
      unfold gaussian
      fun_prop
  · unfold gaussian
    fun_prop
  · filter_upwards [hnonneg] with l hl
    intro x hx
    have hpow : 0 ≤ l^(n+1) := pow_nonneg hl _
    unfold gaussian
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpow (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ hpow
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le hl)
  · exact Eventually.of_forall fun l x _ => by
      convert (((hasDerivAt_id x).const_mul l).exp.const_mul (l^n)) using 1
      · rfl
      · dsimp
        rw [pow_succ]
        unfold gaussian
        ring

lemma spectrum_potential_hasDerivAt {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {t : ℝ} (ht : t < 1) :
    HasDerivAt (pullbackPotential V) (∫ l, l * gaussian l t ∂nu) t := by
  have hder := spectral_moment_hasDerivAt (spectrum_nonneg_ae hs) hs.2.2.1 ht 0
  simp only [pow_zero, one_mul, zero_add, pow_one] at hder
  apply hder.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ht] with x hx
  exact hs.2.2.2 x hx

lemma normalizedSpectrum_potential_hasDerivAt {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun x => (spectrumMass nu)⁻¹ * pullbackPotential V x)
      (∫ l, gaussian l t ∂normalizedSpectrum nu) t := by
  rw [normalizedSpectrum_integral hs]
  exact (spectrum_potential_hasDerivAt hs ht).const_mul _

lemma normalizedSpectrum_nonneg_ae {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) : ∀ᵐ l ∂normalizedSpectrum nu, 0 ≤ l := by
  rw [ae_iff]
  simpa only [not_le, Iio_def] using normalizedSpectrum_nonnegative hs

lemma normalizedSpectrum_moment_hasDerivAt {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {t : ℝ} (ht : t < 1) (n : ℕ) :
    HasDerivAt (fun x => ∫ l, l^n * gaussian l x ∂normalizedSpectrum nu)
      (∫ l, l^(n+1) * gaussian l t ∂normalizedSpectrum nu) t :=
  spectral_moment_hasDerivAt (normalizedSpectrum_nonneg_ae hs)
    (fun _ ht n => normalizedSpectrum_moment_integrable hs ht n) ht n

lemma normalizedSpectrum_g_hasDerivAt {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun x => ∫ l, gaussian l x ∂normalizedSpectrum nu)
      (∫ l, l * gaussian l t ∂normalizedSpectrum nu) t := by
  simpa only [pow_zero, one_mul, zero_add, pow_one] using
    normalizedSpectrum_moment_hasDerivAt hs ht 0

lemma normalizedSpectrum_g_pos {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {t : ℝ} (ht : t < 1) :
    0 < ∫ l, gaussian l t ∂normalizedSpectrum nu := by
  let := normalizedSpectrum_probability hs
  exact integral_exp_pos (normalizedSpectrum_exp_integrable hs ht)

lemma normalizedSpectrum_g_le_one {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {t : ℝ} (ht : t ≤ 0) :
    (∫ l, gaussian l t ∂normalizedSpectrum nu) ≤ 1 := by
  let := normalizedSpectrum_probability hs
  have hbound : ∀ᵐ l ∂normalizedSpectrum nu, gaussian l t ≤ 1 := by
    filter_upwards [normalizedSpectrum_nonneg_ae hs] with l hl
    unfold gaussian
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hl ht)
  simpa using integral_mono_ae (normalizedSpectrum_exp_integrable hs (by linarith))
    (integrable_const (1 : ℝ)) hbound

lemma normalizedSpectrum_g_zero {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) : (∫ l, gaussian l 0 ∂normalizedSpectrum nu) = 1 := by
  let := normalizedSpectrum_probability hs
  simp [gaussian]

lemma spectrum_exp_integrable {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {t : ℝ} (ht : t < 1) :
    Integrable (fun l => gaussian l t) nu := by
  simpa only [pow_zero, one_mul] using hs.2.2.1 t ht 0

lemma spectrum_triangle_arguments {p : Param} (hp : triangle p) :
    -p.1 < 1 ∧ -p.2 < 1 ∧ p.1*p.2 < 1 ∧
      2*p.1^2-1 < 1 ∧ 2*p.2^2-1 < 1 := by
  rcases hp with ⟨ha, hab, hb⟩
  have hapos : p.1 ≤ 1/2 := hab.trans hb
  have hbpos : 0 ≤ p.2 := ha.trans hab
  have habound := mul_le_mul hapos hb hbpos (by norm_num : (0 : ℝ) ≤ 1/2)
  have ha2 := mul_nonneg ha (sub_nonneg.mpr hapos)
  have hb2 := mul_nonneg hbpos (sub_nonneg.mpr hb)
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma spectrum_energy_integrable {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {p : Param} (hp : triangle p) :
    Integrable (fun l => energyAt l p) nu := by
  obtain ⟨ha, hb, hab, haa, hbb⟩ := spectrum_triangle_arguments hp
  exact (((((spectrum_exp_integrable hs ha).const_mul 2).add
    ((spectrum_exp_integrable hs hb).const_mul 2)).add
    ((spectrum_exp_integrable hs hab).const_mul 4)).add
    (spectrum_exp_integrable hs haa)).add (spectrum_exp_integrable hs hbb)

lemma spectrum_integral_energy {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {p : Param} (hp : triangle p) :
    (∫ l, energyAt l p ∂nu) = familyEnergy (pullbackPotential V) p := by
  obtain ⟨ha, hb, hab, haa, hbb⟩ := spectrum_triangle_arguments hp
  have ia := spectrum_exp_integrable hs ha
  have ib := spectrum_exp_integrable hs hb
  have iab := spectrum_exp_integrable hs hab
  have iaa := spectrum_exp_integrable hs haa
  have ibb := spectrum_exp_integrable hs hbb
  have i2 : Integrable (fun l => 2*gaussian l (-p.1) + 2*gaussian l (-p.2)) nu :=
    (ia.const_mul 2).add (ib.const_mul 2)
  have i3 : Integrable (fun l => 2*gaussian l (-p.1) + 2*gaussian l (-p.2) +
      4*gaussian l (p.1*p.2)) nu := i2.add (iab.const_mul 4)
  have i4 : Integrable (fun l => 2*gaussian l (-p.1) + 2*gaussian l (-p.2) +
      4*gaussian l (p.1*p.2) + gaussian l (2*p.1^2-1)) nu := i3.add iaa
  unfold energyAt familyEnergy Foundation.depthEnergy
  rw [integral_add i4 ibb, integral_add i3 iaa, integral_add i2 (iab.const_mul 4),
    integral_add (ia.const_mul 2) (ib.const_mul 2)]
  simp only [integral_const_mul]
  rw [← hs.2.2.2 _ ha, ← hs.2.2.2 _ hb, ← hs.2.2.2 _ hab,
    ← hs.2.2.2 _ haa, ← hs.2.2.2 _ hbb]

lemma mul_normalizedDifference (s : ℝ) (p : Param) (l : ℝ) :
    l * normalizedDifference s p l = -diagonalGap l s p := by
  by_cases hl : l = 0
  · subst l
    simp [normalizedDifference, diagonalGap, energyAt, familyEnergy,
      Foundation.depthEnergy, gaussian]
  · simp only [normalizedDifference, ite_eq_right hl]
    field_simp

lemma normalizedSpectrum_difference_integrable {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {s : ℝ} (hsq : triangle (square s))
    {p : Param} (hp : triangle p) :
    Integrable (normalizedDifference s p) (normalizedSpectrum nu) := by
  rw [normalizedSpectrum_integrable_iff hs]
  simp_rw [mul_normalizedDifference]
  exact ((spectrum_energy_integrable hs hp).sub (spectrum_energy_integrable hs hsq)).neg

lemma normalizedSpectrum_integral_difference {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {s : ℝ} (hsq : triangle (square s))
    {p : Param} (hp : triangle p) :
    (∫ l, normalizedDifference s p l ∂normalizedSpectrum nu) =
      (spectrumMass nu)⁻¹ *
        (familyEnergy (pullbackPotential V) (square s) - familyEnergy (pullbackPotential V) p) := by
  rw [normalizedSpectrum_integral hs]
  simp_rw [mul_normalizedDifference]
  unfold diagonalGap
  rw [integral_neg, integral_sub (spectrum_energy_integrable hs hp)
    (spectrum_energy_integrable hs hsq), spectrum_integral_energy hs hp,
    spectrum_integral_energy hs hsq]
  ring

lemma normalizedSpectrum_g_monotoneOn {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) :
    MonotoneOn (fun x => ∫ l, gaussian l x ∂normalizedSpectrum nu) (Iio 1) := by
  intro x hx y hy hxy
  apply integral_mono_ae (normalizedSpectrum_exp_integrable hs hx)
    (normalizedSpectrum_exp_integrable hs hy)
  filter_upwards [normalizedSpectrum_nonneg_ae hs] with l hl
  unfold gaussian
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hl)

/-- Energy-difference kernel divided by the spectral exponent, with its linear
potential value at exponent zero. -/
def spectralEnergyDiff (q p : Param) (l : ℝ) : ℝ :=
  if l = 0 then familyEnergy id q - familyEnergy id p
    else (energyAt l q - energyAt l p) / l

lemma mul_spectralEnergyDiff (q p : Param) (l : ℝ) :
    l * spectralEnergyDiff q p l = energyAt l q - energyAt l p := by
  by_cases hl : l = 0
  · subst l
    simp [spectralEnergyDiff, energyAt, familyEnergy, Foundation.depthEnergy, gaussian]
  · simp only [spectralEnergyDiff, ite_eq_right hl]
    field_simp

lemma normalizedSpectrum_energyDiff_integrable {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {q p : Param} (hq : triangle q) (hp : triangle p) :
    Integrable (spectralEnergyDiff q p) (normalizedSpectrum nu) := by
  rw [normalizedSpectrum_integrable_iff hs]
  simp_rw [mul_spectralEnergyDiff]
  exact (spectrum_energy_integrable hs hq).sub (spectrum_energy_integrable hs hp)

lemma normalizedSpectrum_integral_energyDiff {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {q p : Param} (hq : triangle q) (hp : triangle p) :
    (∫ l, spectralEnergyDiff q p l ∂normalizedSpectrum nu) =
      (spectrumMass nu)⁻¹ *
        (familyEnergy (pullbackPotential V) q - familyEnergy (pullbackPotential V) p) := by
  rw [normalizedSpectrum_integral hs]
  simp_rw [mul_spectralEnergyDiff]
  rw [integral_sub (spectrum_energy_integrable hs hq) (spectrum_energy_integrable hs hp),
    spectrum_integral_energy hs hq, spectrum_integral_energy hs hp]

lemma familyEnergy_const_mul (c : ℝ) (f : ℝ → ℝ) (p : Param) :
    familyEnergy (fun x => c*f x) p = c*familyEnergy f p := by
  unfold familyEnergy Foundation.depthEnergy
  ring

lemma isMinOn_pos_mul_iff {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ)
    (Omega : Set Param) (p : Param) :
    isMinOn (fun x => c*f x) Omega p ↔ isMinOn f Omega p := by
  constructor
  · rintro ⟨hp, hmin⟩
    refine ⟨hp, fun q hq => ?_⟩
    have hh := hmin q hq
    rw [familyEnergy_const_mul, familyEnergy_const_mul] at hh
    exact (mul_le_mul_iff_right₀ hc).mp hh
  · rintro ⟨hp, hmin⟩
    refine ⟨hp, fun q hq => ?_⟩
    rw [familyEnergy_const_mul, familyEnergy_const_mul]
    exact mul_le_mul_of_nonneg_left (hmin q hq) hc.le

lemma normalizedSpectrum_isMinOn_iff {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) (Omega : Set Param) (p : Param) :
    isMinOn (fun x => (spectrumMass nu)⁻¹ * pullbackPotential V x) Omega p ↔
      isMinOn (pullbackPotential V) Omega p :=
  isMinOn_pos_mul_iff (inv_pos.mpr (spectrumMass_pos hs)) _ _ _


namespace Tightness

/-- A uniform positive exponential moment on the nonnegative half-line implies tightness. -/
theorem exp_moment_tight (μ : ℕ → ProbabilityMeasure ℝ) {c C : ℝ} (hc : 0 < c)
    (hsupport : ∀ n, (μ n : Measure ℝ) (Iio 0) = 0)
    (hint : ∀ n, Integrable (fun x => Real.exp (c*x)) (μ n : Measure ℝ))
    (hbound : ∀ n, (∫ x, Real.exp (c*x) ∂(μ n : Measure ℝ)) ≤ C) :
    IsTightMeasureSet {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ Set.range μ} := by
  have hC : 0 ≤ C := (integral_nonneg (fun x => (Real.exp_pos _).le)).trans (hbound 0)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases htop : ε = ∞
  · exact ⟨∅, isCompact_empty, by simp [htop]⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨M, hM⟩ := exists_gt (max 0 (C / (c * ε.toReal)))
  have hMpos : 0 < M := (le_max_left _ _).trans_lt hM
  have hMc : 0 < c*M := mul_pos hc hMpos
  have hCM : C < (c*M)*ε.toReal := by
    have h := (div_lt_iff₀ (mul_pos hc he)).mp ((le_max_right _ _).trans_lt hM)
    nlinarith
  refine ⟨Icc 0 M, isCompact_Icc, ?_⟩
  rintro ν ⟨ρ, ⟨n, rfl⟩, rfl⟩
  have hi := (hint n).div_const (c*M)
  have hnn : 0 ≤ᵐ[(μ n : Measure ℝ)] (fun x => Real.exp (c*x)/(c*M)) :=
    ae_of_all _ (fun x => (div_pos (Real.exp_pos _) hMc).le)
  have htail : (μ n : Measure ℝ) (Ioi M) ≤
      ENNReal.ofReal (∫ x, Real.exp (c*x)/(c*M) ∂(μ n : Measure ℝ)) := by
    apply hi.measure_le_integral hnn
    intro x hx
    apply (le_div_iff₀ hMc).mpr
    have hh := Real.add_one_le_exp (c*x)
    have hcx : c*M ≤ c*x := mul_le_mul_of_nonneg_left hx.le hc.le
    nlinarith
  calc
    (μ n : Measure ℝ) (Icc 0 M)ᶜ ≤
        (μ n : Measure ℝ) (Iio 0) + (μ n : Measure ℝ) (Ioi M) := by
      have hset : (Icc (0 : ℝ) M)ᶜ = Iio 0 ∪ Ioi M := by
        ext x
        simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
      rw [hset]
      exact measure_union_le _ _
    _ = (μ n : Measure ℝ) (Ioi M) := by rw [hsupport n, zero_add]
    _ ≤ ENNReal.ofReal (∫ x, Real.exp (c*x)/(c*M) ∂(μ n : Measure ℝ)) := htail
    _ ≤ ENNReal.ofReal ε.toReal := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_div]
      exact ((div_le_div_of_nonneg_right (hbound n) hMc.le).trans
        ((div_le_iff₀ hMc).mpr (by nlinarith [hCM])))
    _ = ε := ENNReal.ofReal_toReal htop

/-- Support on the nonnegative half-line is preserved by weak convergence. -/
theorem nonnegative_support_limit (μ : ℕ → ProbabilityMeasure ℝ) {ρ : ProbabilityMeasure ℝ}
    (hlim : Tendsto μ atTop (𝓝 ρ))
    (hsupport : ∀ n, (μ n : Measure ℝ) (Iio 0) = 0) :
    (ρ : Measure ℝ) (Iio 0) = 0 := by
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
    (isOpen_Iio : IsOpen (Iio (0 : ℝ)))
  simp_rw [hsupport] at h
  exact le_antisymm (by simpa only [liminf_const] using h) bot_le

/-- The unbounded continuous-function form of Portmanteau yields a finite limit
moment, with the same bound, without assuming integrability of the limit first. -/
theorem continuous_nonnegative_moment_limit (μ : ℕ → ProbabilityMeasure ℝ)
    {ρ : ProbabilityMeasure ℝ} (hlim : Tendsto μ atTop (𝓝 ρ))
    {f : ℝ → ℝ} (hf : Continuous f) (hnonneg : ∀ x, 0 ≤ f x)
    {C : ℝ} (hint : ∀ n, Integrable f (μ n : Measure ℝ))
    (hbound : ∀ n, (∫ x, f x ∂(μ n : Measure ℝ)) ≤ C) :
    Integrable f (ρ : Measure ℝ) ∧ (∫ x, f x ∂(ρ : Measure ℝ)) ≤ C := by
  have hC : 0 ≤ C := (integral_nonneg hnonneg).trans (hbound 0)
  have hlin := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hf hnonneg (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG)
  have hlinbound : (∫⁻ x, ENNReal.ofReal (f x) ∂(ρ : Measure ℝ)) ≤ ENNReal.ofReal C := by
    apply hlin.trans
    apply liminf_le_of_frequently_le'
    exact (Eventually.of_forall fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ hnonneg)]
      exact ENNReal.ofReal_le_ofReal (hbound n)).frequently
  have hfinite : (∫⁻ x, ENNReal.ofReal (f x) ∂(ρ : Measure ℝ)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlinbound
  have hi : Integrable f (ρ : Measure ℝ) :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all _ hnonneg)).mp hfinite
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnonneg)] at hlinbound
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hlinbound

/-- Prokhorov subsequence extraction, with support and the exponential moment
bound passed to the limit. -/
theorem exists_exp_moment_subseq (μ : ℕ → ProbabilityMeasure ℝ) {c C : ℝ} (hc : 0 < c)
    (hsupport : ∀ n, (μ n : Measure ℝ) (Iio 0) = 0)
    (hint : ∀ n, Integrable (fun x => Real.exp (c*x)) (μ n : Measure ℝ))
    (hbound : ∀ n, (∫ x, Real.exp (c*x) ∂(μ n : Measure ℝ)) ≤ C) :
    ∃ (ρ : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ρ) ∧ (ρ : Measure ℝ) (Iio 0) = 0 ∧
      Integrable (fun x => Real.exp (c*x)) (ρ : Measure ℝ) ∧
      (∫ x, Real.exp (c*x) ∂(ρ : Measure ℝ)) ≤ C := by
  have hcompact := isCompact_closure_of_isTightMeasureSet (exp_moment_tight μ hc hsupport hint hbound)
  obtain ⟨ρ, _, φ, hφ, hlim⟩ := hcompact.isSeqCompact (fun n => subset_closure (mem_range_self n))
  have hmoment := continuous_nonnegative_moment_limit (μ ∘ φ) hlim
    (by fun_prop : Continuous (fun x : ℝ => Real.exp (c*x)))
    (fun x => (Real.exp_pos _).le) (fun n => hint (φ n)) (fun n => hbound (φ n))
  exact ⟨ρ, φ, hφ, hlim, nonnegative_support_limit (μ ∘ φ) hlim (fun n => hsupport (φ n)),
    hmoment.1, hmoment.2⟩

/-- Finite initial exceptions do not affect extraction. -/
theorem exists_exp_moment_subseq_eventually (μ : ℕ → ProbabilityMeasure ℝ)
    {c C : ℝ} (hc : 0 < c)
    (htail : ∀ᶠ n in atTop, (μ n : Measure ℝ) (Iio 0) = 0 ∧
      Integrable (fun x => Real.exp (c*x)) (μ n : Measure ℝ) ∧
      (∫ x, Real.exp (c*x) ∂(μ n : Measure ℝ)) ≤ C) :
    ∃ (ρ : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ρ) ∧ (ρ : Measure ℝ) (Iio 0) = 0 ∧
      Integrable (fun x => Real.exp (c*x)) (ρ : Measure ℝ) ∧
      (∫ x, Real.exp (c*x) ∂(ρ : Measure ℝ)) ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  have hn (n : ℕ) : N ≤ n+N := by omega
  obtain ⟨ρ, φ, hφ, hlim, hs, hi, hb⟩ :=
    exists_exp_moment_subseq (fun n => μ (n+N)) hc
      (fun n => (hN (n+N) (hn n)).1)
      (fun n => (hN (n+N) (hn n)).2.1)
      (fun n => (hN (n+N) (hn n)).2.2)
  refine ⟨ρ, (fun n => φ n+N), ?_, ?_, hs, hi, hb⟩
  · intro i j hij
    exact Nat.add_lt_add_right (hφ hij) N
  · simpa only [Function.comp_def] using hlim

/-- On a nonnegative spectrum, decreasing the exponent decreases its moment. -/
theorem exp_moment_mono {μ : Measure ℝ} (hsupport : μ (Iio 0) = 0)
    {a b : ℝ} (hab : a ≤ b)
    (hint : Integrable (fun x => Real.exp (b*x)) μ) :
    Integrable (fun x => Real.exp (a*x)) μ ∧
      (∫ x, Real.exp (a*x) ∂μ) ≤ ∫ x, Real.exp (b*x) ∂μ := by
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    simpa only [not_le, Set.Iio] using hsupport
  have hmono : ∀ᵐ x ∂μ, Real.exp (a*x) ≤ Real.exp (b*x) := by
    filter_upwards [hae] with x hx
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hx)
  have hi : Integrable (fun x => Real.exp (a*x)) μ := by
    apply hint.mono' (by fun_prop)
    filter_upwards [hmono] with x hx
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hx
  exact ⟨hi, integral_mono_ae hi hint hmono⟩

/-- The moving-depth radial bound supplies one fixed positive exponent and one
uniform moment bound on a tail, exactly the input needed for Prokhorov. -/
theorem radial_bound_fixed_moment (μ : ℕ → ProbabilityMeasure ℝ) (r : ℕ → ℝ)
    {t : ℝ} (ht : 0 < t) (hr : Tendsto r atTop (𝓝 t))
    (hsupport : ∀ n, (μ n : Measure ℝ) (Iio 0) = 0)
    (hint : ∀ n, Integrable (fun x => Real.exp (r n^2*x)) (μ n : Measure ℝ))
    (hbound : ∀ᶠ n in atTop,
      2*r n*(∫ x, Real.exp (r n^2*x) ∂(μ n : Measure ℝ)) ≤ 1) :
    ∀ᶠ n in atTop, (μ n : Measure ℝ) (Iio 0) = 0 ∧
      Integrable (fun x => Real.exp ((t^2/4)*x)) (μ n : Measure ℝ) ∧
      (∫ x, Real.exp ((t^2/4)*x) ∂(μ n : Measure ℝ)) ≤ 1/t := by
  have he : ∀ᶠ n in atTop, t/2 < r n := hr.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [he, hbound] with n hnr hn
  have hm := exp_moment_mono (hsupport n) (show t^2/4 ≤ r n^2 by nlinarith) (hint n)
  refine ⟨hsupport n, hm.1, hm.2.trans ?_⟩
  have hpos : 0 ≤ ∫ x, Real.exp (r n^2*x) ∂(μ n : Measure ℝ) :=
    integral_nonneg (fun x => (Real.exp_pos _).le)
  apply (le_div_iff₀ ht).mpr
  nlinarith

end Tightness

namespace WeakLimits

/-- A continuous function bounded below retains an upper integral bound under
weak convergence, without requiring uniform integrability. -/
theorem integral_upper_limit
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {F : X → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : 0 ≤ C) (hlower : ∀ q, -C ≤ F q)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hint : ∀ᶠ n in atTop, Integrable F (μs n : Measure X))
    (hbound : ∀ᶠ n in atTop, (∫ q, F q ∂(μs n : Measure X)) ≤ e n) :
    Integrable F (μ : Measure X) ∧ (∫ q, F q ∂(μ : Measure X)) ≤ 0 := by
  have hG : Continuous (fun q => F q + C) := hF.add continuous_const
  have hGnonneg : 0 ≤ (fun q => F q + C) := fun q => by
    change 0 ≤ F q + C
    linarith [hlower q]
  have hport := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hG hGnonneg (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG)
  have hcomparison : ∀ᶠ n in atTop,
      (∫⁻ q, ENNReal.ofReal (F q + C) ∂(μs n : Measure X)) ≤ ENNReal.ofReal (e n + C) := by
    filter_upwards [hint, hbound] with n hn hb
    have hgint : Integrable (fun q => F q + C) (μs n : Measure X) := hn.add (integrable_const C)
    rw [← ofReal_integral_eq_lintegral_ofReal hgint
      (Eventually.of_forall hGnonneg), integral_add hn (integrable_const C)]
    simp only [integral_const, probReal_univ, one_smul]
    apply ENNReal.ofReal_le_ofReal
    linarith
  have hlim : Tendsto (fun n => ENNReal.ofReal (e n + C)) atTop (𝓝 (ENNReal.ofReal C)) := by
    exact (ENNReal.continuous_ofReal.tendsto C).comp (by simpa using he.add_const C)
  have hlintegral : (∫⁻ q, ENNReal.ofReal (F q + C) ∂(μ : Measure X)) ≤ ENNReal.ofReal C := by
    exact hport.trans ((Filter.liminf_le_liminf hcomparison).trans_eq hlim.liminf_eq)
  have hGint : Integrable (fun q => F q + C) (μ : Measure X) :=
    (lintegral_ofReal_ne_top_iff_integrable hG.aestronglyMeasurable
      (Eventually.of_forall hGnonneg)).mp (lt_of_le_of_lt hlintegral ENNReal.ofReal_lt_top).ne
  have hFint : Integrable F (μ : Measure X) := by
    have hh := hGint.sub (integrable_const C)
    change Integrable (fun q => F q + C - C) (μ : Measure X) at hh
    simpa only [add_sub_cancel_right] using hh
  refine ⟨hFint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hGint (Eventually.of_forall hGnonneg),
    integral_add hFint (integrable_const C)] at hlintegral
  have hh : (∫ q, F q ∂(μ : Measure X)) + C ≤ C := by
    simpa using (ENNReal.ofReal_le_ofReal_iff hC).mp hlintegral
  linarith

section Joint

variable {P : Type*} [MeasurableSpace P] [TopologicalSpace P]
  [OpensMeasurableSpace P] [SecondCountableTopology P] [PseudoMetrizableSpace P]

/-- Embed a parameter and a probability measure into a joint probability measure. -/
noncomputable def joint (s : P) (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure (P × ℝ) :=
  (diracProba s).prod μ

theorem joint_tendsto {ss : ℕ → P} {s : P} {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hs : Tendsto ss atTop (𝓝 s))
    (hμ : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n => joint (ss n) (μs n)) atTop (𝓝 (joint s μ)) := by
  exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (((continuous_diracProba.tendsto s).comp hs).prodMk_nhds hμ)

omit [TopologicalSpace P] [OpensMeasurableSpace P] [SecondCountableTopology P]
  [PseudoMetrizableSpace P] in
theorem joint_toMeasure (s : P) (μ : ProbabilityMeasure ℝ) :
    (joint s μ : Measure (P × ℝ)) = Measure.map (Prod.mk s) (μ : Measure ℝ) := by
  change (Measure.dirac s).prod (μ : Measure ℝ) = _
  exact Measure.dirac_prod s

omit [SecondCountableTopology P] [PseudoMetrizableSpace P] in
theorem integral_joint (s : P) (μ : ProbabilityMeasure ℝ) {F : P × ℝ → ℝ}
    (hF : Continuous F) :
    (∫ q, F q ∂(joint s μ : Measure (P × ℝ))) = ∫ l, F (s,l) ∂(μ : Measure ℝ) := by
  rw [joint_toMeasure]
  exact integral_map measurable_prodMk_left.aemeasurable hF.aestronglyMeasurable

omit [SecondCountableTopology P] [PseudoMetrizableSpace P] in
theorem integrable_joint_iff (s : P) (μ : ProbabilityMeasure ℝ) {F : P × ℝ → ℝ}
    (hF : Continuous F) :
    Integrable F (joint s μ : Measure (P × ℝ)) ↔
      Integrable (fun l => F (s,l)) (μ : Measure ℝ) := by
  rw [joint_toMeasure]
  exact integrable_map_measure hF.aestronglyMeasurable measurable_prodMk_left.aemeasurable

/-- Bounded joint kernels may be passed to a simultaneous parameter/measure limit. -/
theorem joint_integral_tendsto {ss : ℕ → P} {s : P} {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hs : Tendsto ss atTop (𝓝 s))
    (hμ : Tendsto μs atTop (𝓝 μ)) (F : (P × ℝ) →ᵇ ℝ) :
    Tendsto (fun n => ∫ l, F (ss n,l) ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ l, F (s,l) ∂(μ : Measure ℝ))) := by
  have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (joint_tendsto hs hμ) F
  simpa only [integral_joint _ _ F.continuous] using hh

/-- Lower-bounded continuous joint kernels retain upper bounds under weak
convergence. This is a Fatou argument, not a uniform-integrability assumption. -/
theorem joint_integral_upper_limit {ss : ℕ → P} {s : P}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hs : Tendsto ss atTop (𝓝 s)) (hμ : Tendsto μs atTop (𝓝 μ))
    {F : P × ℝ → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : 0 ≤ C) (hlower : ∀ q, -C ≤ F q)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hint : ∀ᶠ n in atTop, Integrable (fun l => F (ss n,l)) (μs n : Measure ℝ))
    (hbound : ∀ᶠ n in atTop, (∫ l, F (ss n,l) ∂(μs n : Measure ℝ)) ≤ e n) :
    Integrable (fun l => F (s,l)) (μ : Measure ℝ) ∧
      (∫ l, F (s,l) ∂(μ : Measure ℝ)) ≤ 0 := by
  have hint' : ∀ᶠ n in atTop, Integrable F (joint (ss n) (μs n) : Measure (P × ℝ)) := by
    filter_upwards [hint] with n hn
    exact (integrable_joint_iff _ _ hF).mpr hn
  have hbound' : ∀ᶠ n in atTop,
      (∫ q, F q ∂(joint (ss n) (μs n) : Measure (P × ℝ))) ≤ e n := by
    simpa only [integral_joint _ _ hF] using hbound
  obtain ⟨hintlim, hboundlim⟩ :=
    integral_upper_limit (joint_tendsto hs hμ) hF hC hlower he hint' hbound'
  exact ⟨(integrable_joint_iff _ _ hF).mp hintlim, by
    simpa only [integral_joint _ _ hF] using hboundlim⟩

/-- It is enough to have the common lower bound almost everywhere for the
sequence and the limit: truncate below, apply Fatou, and remove the truncation. -/
theorem joint_integral_upper_limit_ae {ss : ℕ → P} {s : P}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hs : Tendsto ss atTop (𝓝 s)) (hμ : Tendsto μs atTop (𝓝 μ))
    {F : P × ℝ → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : 0 ≤ C)
    (hlower : ∀ᶠ n in atTop, ∀ᵐ l ∂(μs n : Measure ℝ), -C ≤ F (ss n,l))
    (hlowerlim : ∀ᵐ l ∂(μ : Measure ℝ), -C ≤ F (s,l))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hint : ∀ᶠ n in atTop, Integrable (fun l => F (ss n,l)) (μs n : Measure ℝ))
    (hbound : ∀ᶠ n in atTop, (∫ l, F (ss n,l) ∂(μs n : Measure ℝ)) ≤ e n) :
    Integrable (fun l => F (s,l)) (μ : Measure ℝ) ∧
      (∫ l, F (s,l) ∂(μ : Measure ℝ)) ≤ 0 := by
  let G : P × ℝ → ℝ := fun q => max (F q) (-C)
  have hG : Continuous G := hF.max continuous_const
  have heq : ∀ᶠ n in atTop,
      (fun l => F (ss n,l)) =ᵐ[(μs n : Measure ℝ)] (fun l => G (ss n,l)) := by
    filter_upwards [hlower] with n hn
    filter_upwards [hn] with l hl
    exact (max_eq_left hl).symm
  have hGint : ∀ᶠ n in atTop, Integrable (fun l => G (ss n,l)) (μs n : Measure ℝ) := by
    filter_upwards [heq, hint] with n heq hn
    exact hn.congr heq
  have hGbound : ∀ᶠ n in atTop, (∫ l, G (ss n,l) ∂(μs n : Measure ℝ)) ≤ e n := by
    filter_upwards [heq, hbound] with n heq hn
    rwa [← integral_congr_ae heq]
  obtain ⟨hGintlim, hGboundlim⟩ := joint_integral_upper_limit hs hμ hG hC
    (fun q => le_max_right _ _) he hGint hGbound
  have heqlim : (fun l => G (s,l)) =ᵐ[(μ : Measure ℝ)] (fun l => F (s,l)) := by
    filter_upwards [hlowerlim] with l hl
    exact max_eq_left hl
  exact ⟨hGintlim.congr heqlim, by rwa [integral_congr_ae heqlim] at hGboundlim⟩

/-- In particular, a nonnegative joint kernel preserves any fixed moment bound.
This also applies to varying exponents in exponential moments. -/
theorem joint_nonnegative_moment_limit {ss : ℕ → P} {s : P}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hs : Tendsto ss atTop (𝓝 s)) (hμ : Tendsto μs atTop (𝓝 μ))
    {F : P × ℝ → ℝ} (hF : Continuous F) (hnonneg : ∀ q, 0 ≤ F q)
    {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ᶠ n in atTop, Integrable (fun l => F (ss n,l)) (μs n : Measure ℝ))
    (hbound : ∀ᶠ n in atTop, (∫ l, F (ss n,l) ∂(μs n : Measure ℝ)) ≤ C) :
    Integrable (fun l => F (s,l)) (μ : Measure ℝ) ∧
      (∫ l, F (s,l) ∂(μ : Measure ℝ)) ≤ C := by
  let G : P × ℝ → ℝ := fun q => F q - C
  have hG : Continuous G := hF.sub continuous_const
  have hGint : ∀ᶠ n in atTop, Integrable (fun l => G (ss n,l)) (μs n : Measure ℝ) := by
    filter_upwards [hint] with n hn
    exact hn.sub (integrable_const C)
  have hGbound : ∀ᶠ n in atTop, (∫ l, G (ss n,l) ∂(μs n : Measure ℝ)) ≤ (0 : ℝ) := by
    filter_upwards [hint, hbound] with n hn hb
    change (∫ l, F (ss n,l) - C ∂(μs n : Measure ℝ)) ≤ 0
    rw [integral_sub hn (integrable_const C)]
    simpa using sub_nonpos.mpr hb
  obtain ⟨hGintlim, hGboundlim⟩ := joint_integral_upper_limit hs hμ hG hC
    (fun q => by dsimp [G]; linarith [hnonneg q]) tendsto_const_nhds hGint hGbound
  have hFintlim : Integrable (fun l => F (s,l)) (μ : Measure ℝ) := by
    have hh := hGintlim.add (integrable_const C)
    change Integrable (fun l => F (s,l) - C + C) (μ : Measure ℝ) at hh
    simpa only [sub_add_cancel] using hh
  refine ⟨hFintlim, ?_⟩
  change (∫ l, F (s,l) - C ∂(μ : Measure ℝ)) ≤ 0 at hGboundlim
  rw [integral_sub hFintlim (integrable_const C)] at hGboundlim
  simpa using hGboundlim

end Joint
end WeakLimits


/-- The normalized exponential kernel, with its continuous zero-exponent value. -/
def expPrimitive (l u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, gaussian l v

@[fun_prop] theorem continuous_expPrimitive : Continuous (fun q : ℝ × ℝ => expPrimitive q.1 q.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
  · unfold gaussian
    fun_prop
  · exact continuous_snd

theorem expPrimitive_hasDerivAt (l u : ℝ) :
    HasDerivAt (expPrimitive l) (gaussian l u) u := by
  have hc : Continuous (gaussian l) := by unfold gaussian; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

@[simp] theorem expPrimitive_zero (u : ℝ) : expPrimitive 0 u = u := by
  simp [expPrimitive, gaussian]

@[simp] theorem expPrimitive_at_zero (l : ℝ) : expPrimitive l 0 = 0 := by
  simp [expPrimitive]

theorem expPrimitive_of_ne {l : ℝ} (hl : l ≠ 0) (u : ℝ) :
    expPrimitive l u = (gaussian l u - 1)/l := by
  have hd (v : ℝ) : HasDerivAt (fun x => gaussian l x / l) (gaussian l v) v := by
    convert ((((hasDerivAt_id v).const_mul l).exp).div_const l) using 1
    · rfl
    · dsimp [gaussian]
      field_simp
  have hi : IntervalIntegrable (gaussian l) volume 0 u := by
    apply Continuous.intervalIntegrable
    unfold gaussian
    fun_prop
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) hi
  simpa [expPrimitive, gaussian, sub_div] using heq

theorem energy_l_zero_hasDerivAt (p : Param) :
    HasDerivAt (fun l => energyAt l p) (familyEnergy id p) 0 := by
  have hd (u : ℝ) : HasDerivAt (fun l => gaussian l u) u 0 := by
    simpa [gaussian] using ((hasDerivAt_id (0 : ℝ)).mul_const u).exp
  convert (((((hd (-p.1)).const_mul 2).add ((hd (-p.2)).const_mul 2)).add
    ((hd (p.1*p.2)).const_mul 4)).add (hd (2*p.1^2-1))).add (hd (2*p.2^2-1)) using 1 <;> rfl

/-- The registered energy kernel agrees with the continuously extended primitive kernel. -/
theorem normalizedDifference_eq (s : ℝ) (p : Param) (l : ℝ) :
    normalizedDifference s p l =
      familyEnergy (expPrimitive l) (square s) - familyEnergy (expPrimitive l) p := by
  by_cases hl : l = 0
  · subst l
    rw [normalizedDifference, ite_eq_left rfl]
    have hd := (energy_l_zero_hasDerivAt (square s)).fun_sub (energy_l_zero_hasDerivAt p)
    have heq : (fun x => -diagonalGap x s p) =
        (fun x => energyAt x (square s) - energyAt x p) := by
      funext x
      unfold diagonalGap
      ring
    rw [heq, hd.deriv]
    rw [show expPrimitive 0 = id by funext u; exact expPrimitive_zero u]
  · rw [normalizedDifference, ite_eq_right hl]
    unfold diagonalGap energyAt familyEnergy Foundation.depthEnergy
    simp only [expPrimitive_of_ne hl]
    field_simp
    ring

theorem continuous_primitive_energy :
    Continuous (fun q : Param × ℝ => familyEnergy (expPrimitive q.2) q.1) := by
  unfold familyEnergy Foundation.depthEnergy
  fun_prop (disch := exact continuous_expPrimitive)

/-- Derivative normalization makes all nonpositive-inner-product terms uniformly Lipschitz. -/
theorem nonpositive_lipschitz {f g : ℝ → ℝ}
    (hd : ∀ u < 1, HasDerivAt f (g u) u)
    (hg : ∀ u ≤ 0, 0 ≤ g u ∧ g u ≤ 1) {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    |f v-f u| ≤ |v-u| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (hx : x ∈ Iic (0 : ℝ)) => (hd x (by change x ≤ 0 at hx; linarith)).hasDerivWithinAt)
    (fun x (hx : x ∈ Iic (0 : ℝ)) => show ‖g x‖ ≤ (1 : ℝ) by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg x hx).1]
      exact (hg x hx).2) (convex_Iic (0 : ℝ)) hu hv
  simpa only [Real.norm_eq_abs, one_mul] using h

theorem monotone_potential {f g : ℝ → ℝ}
    (hd : ∀ u < 1, HasDerivAt f (g u) u) (hg : ∀ u < 1, 0 ≤ g u) :
    MonotoneOn f (Iio 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Iio _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(hd x (interior_subset hx)).deriv]
  exact hg x (interior_subset hx)

/-- A comparison with the retained zero-depth square already controls a positive
exponential moment. This avoids needing a separate strong-convexity minimizer. -/
theorem origin_energy_bound {f g : ℝ → ℝ}
    (hd : ∀ u < 1, HasDerivAt f (g u) u)
    (hg0 : ∀ u ≤ 0, 0 ≤ g u ∧ g u ≤ 1) (hg : ∀ u < 1, 0 ≤ g u)
    {p : Param} (hp : triangle p)
    (hmin : familyEnergy f p ≤ familyEnergy f (square 0)) :
    f (z p)-f 0 ≤ 1/2 := by
  have ha0 := hp.1
  have hb0 := ha0.trans hp.2.1
  have ha : p.1 ≤ (1/2 : ℝ) := hp.2.1.trans hp.2.2
  have hb := hp.2.2
  have hmono := monotone_potential hd hg
  have hA := nonpositive_lipschitz hd hg0 (u := -p.1) (v := 0) (by linarith) le_rfl
  have hB := nonpositive_lipschitz hd hg0 (u := -p.2) (v := 0) (by linarith) le_rfl
  simp only [zero_sub, neg_neg, abs_of_nonneg ha0, abs_of_nonneg hb0] at hA hB
  have hAa : f (-1) ≤ f (2*p.1^2-1) := hmono (by norm_num)
    (show 2*p.1^2-1 < 1 by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha)]) (by nlinarith [sq_nonneg p.1])
  have hBb : f (-1) ≤ f (2*p.2^2-1) := hmono (by norm_num)
    (show 2*p.2^2-1 < 1 by nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb)]) (by nlinarith [sq_nonneg p.2])
  unfold familyEnergy Foundation.depthEnergy square at hmin
  dsimp at hmin
  norm_num at hmin
  unfold z
  have hA' := (le_abs_self (f 0-f (-p.1))).trans hA
  have hB' := (le_abs_self (f 0-f (-p.2))).trans hB
  linarith

/-- The origin comparison bounds g(c) whenever the product is at least 2c. -/
theorem derivative_moment_bound {f g : ℝ → ℝ}
    (hd : ∀ u < 1, HasDerivAt f (g u) u)
    (hg0 : ∀ u ≤ 0, 0 ≤ g u ∧ g u ≤ 1) (hg : ∀ u < 1, 0 ≤ g u)
    (hgm : MonotoneOn g (Iio 1)) {p : Param} (hp : triangle p)
    (hmin : familyEnergy f p ≤ familyEnergy f (square 0))
    {c : ℝ} (hc : 0 < c) (hcp : 2*c ≤ z p) : g c ≤ 1/(2*c) := by
  have ha0 := hp.1
  have hb0 := ha0.trans hp.2.1
  have ha : p.1 ≤ (1/2 : ℝ) := hp.2.1.trans hp.2.2
  have hb := hp.2.2
  have hz : z p ≤ (1/4 : ℝ) := by
    unfold z
    have hh := mul_le_mul ha hb hb0 (show (0 : ℝ) ≤ 1/2 by norm_num)
    norm_num at hh ⊢
    exact hh
  have hcp' : c < z p := by linarith
  have hcz : c < 1 := by linarith
  have hmono := monotone_potential hd hg
  have hslope := (convex_Icc c (z p)).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hd x (by linarith [hx.2])).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (by have h := interior_subset hx; linarith [h.2])).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have h := interior_subset hx
      rw [(hd x (by linarith [h.2])).deriv]
      exact hgm hcz (show x < 1 by linarith [h.2]) h.1)
    c ⟨le_rfl, hcp'.le⟩ (z p) ⟨hcp'.le, le_rfl⟩ hcp'.le
  have hfc : f 0 ≤ f c := hmono (by norm_num) hcz hc.le
  have hbound := origin_energy_bound hd hg0 hg hp hmin
  apply (le_div_iff₀ (by positivity : 0 < 2*c)).mpr
  have hgc := hg c hcz
  nlinarith [mul_nonneg hgc (show 0 ≤ z p-2*c by linarith)]

theorem spectralEnergyDiff_eq (q p : Param) (l : ℝ) :
    spectralEnergyDiff q p l = familyEnergy (expPrimitive l) q - familyEnergy (expPrimitive l) p := by
  by_cases hl : l = 0
  · subst l
    rw [spectralEnergyDiff, ite_eq_left rfl,
      show expPrimitive 0 = id by funext u; exact expPrimitive_zero u]
  · rw [spectralEnergyDiff, ite_eq_right hl]
    unfold energyAt familyEnergy Foundation.depthEnergy
    simp only [expPrimitive_of_ne hl]
    field_simp
    ring

@[fun_prop] theorem continuous_spectralEnergyDiff (p : Param) :
    Continuous (fun q : Param × ℝ => spectralEnergyDiff q.1 p q.2) := by
  simp_rw [spectralEnergyDiff_eq]
  unfold familyEnergy Foundation.depthEnergy
  fun_prop

theorem expPrimitive_mono (l : ℝ) : MonotoneOn (expPrimitive l) (Iio 1) :=
  monotone_potential (fun u _ => expPrimitive_hasDerivAt l u)
    (fun _ _ => (Real.exp_pos _).le)

theorem expPrimitive_negative_bounds {l u : ℝ} (hl : 0 ≤ l) (hu : u ∈ Icc (-1) 0) :
    -1 ≤ expPrimitive l u ∧ expPrimitive l u ≤ 0 := by
  have hLip := nonpositive_lipschitz (fun v _ => expPrimitive_hasDerivAt l v)
    (fun v hv => show 0 ≤ gaussian l v ∧ gaussian l v ≤ 1 from
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hl hv)⟩)
    (u := 0) (v := u) le_rfl hu.2
  simp only [expPrimitive_at_zero, sub_zero, abs_of_nonpos hu.2] at hLip
  have hmono := expPrimitive_mono l (show u < 1 by linarith [hu.2]) (show (0 : ℝ) < 1 by norm_num) hu.2
  simp only [expPrimitive_at_zero] at hmono
  exact ⟨by linarith [neg_le_abs (expPrimitive l u), hu.1], hmono⟩

theorem triangle_negative_arguments {p : Param} (hp : triangle p) :
    -p.1 ∈ Icc (-1) 0 ∧ -p.2 ∈ Icc (-1) 0 ∧
      2*p.1^2-1 ∈ Icc (-1) 0 ∧ 2*p.2^2-1 ∈ Icc (-1) 0 := by
  have ha0 := hp.1
  have hb0 := ha0.trans hp.2.1
  have ha : p.1 ≤ (1/2 : ℝ) := hp.2.1.trans hp.2.2
  have hb := hp.2.2
  have haa := mul_nonneg ha0 (sub_nonneg.mpr ha)
  have hbb := mul_nonneg hb0 (sub_nonneg.mpr hb)
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by nlinarith [sq_nonneg p.1], by nlinarith⟩,
    ⟨by nlinarith [sq_nonneg p.2], by nlinarith⟩⟩

/-- Once the positive product term is ordered, the six nonpositive-inner-product
terms give a common lower bound for the normalized energy kernel. -/
theorem spectralEnergyDiff_lower {q p : Param} (hq : triangle q) (hp : triangle p)
    (hz : z p ≤ z q) {l : ℝ} (hl : 0 ≤ l) : -6 ≤ spectralEnergyDiff q p l := by
  obtain ⟨hqa, hqb, hqaa, hqbb⟩ := triangle_negative_arguments hq
  obtain ⟨hpa, hpb, hpaa, hpbb⟩ := triangle_negative_arguments hp
  have hcross := expPrimitive_mono l (spectrum_triangle_arguments hp).2.2.1
    (spectrum_triangle_arguments hq).2.2.1 hz
  change expPrimitive l (p.1*p.2) ≤ expPrimitive l (q.1*q.2) at hcross
  rw [spectralEnergyDiff_eq]
  unfold familyEnergy Foundation.depthEnergy
  linarith [(expPrimitive_negative_bounds hl hqa).1, (expPrimitive_negative_bounds hl hqb).1,
    (expPrimitive_negative_bounds hl hqaa).1, (expPrimitive_negative_bounds hl hqbb).1,
    (expPrimitive_negative_bounds hl hpa).2, (expPrimitive_negative_bounds hl hpb).2,
    (expPrimitive_negative_bounds hl hpaa).2, (expPrimitive_negative_bounds hl hpbb).2]

/-- A weak spectral limit inherits every retained lower-product energy comparison
by a lower-bounded Fatou argument; no unproved uniform-integrability step is used. -/
theorem energy_comparison_limit (μ : ℕ → ProbabilityMeasure ℝ) {ρ : ProbabilityMeasure ℝ}
    (hμ : Tendsto μ atTop (𝓝 ρ)) (hsupport : ∀ n, (μ n : Measure ℝ) (Iio 0) = 0)
    (hsupportρ : (ρ : Measure ℝ) (Iio 0) = 0) (qs : ℕ → Param)
    (hq : ∀ n, triangle (qs n)) {t : ℝ} (ht : t ∈ Ioo 0 (1/2 : ℝ))
    (hqs : Tendsto qs atTop (𝓝 (square t))) {p : Param} (hp : triangle p)
    (hz : z p < t^2)
    (hint : ∀ n, Integrable (spectralEnergyDiff (qs n) p) (μ n : Measure ℝ))
    (hbound : ∀ n, (∫ l, spectralEnergyDiff (qs n) p l ∂(μ n : Measure ℝ)) ≤ 0) :
    Integrable (normalizedDifference t p) (ρ : Measure ℝ) ∧
      (∫ l, normalizedDifference t p l ∂(ρ : Measure ℝ)) ≤ 0 := by
  have hprodlim : Tendsto (fun n => z (qs n)) atTop (𝓝 (t^2)) := by
    simpa [z, square, pow_two] using hqs.fst_nhds.mul hqs.snd_nhds
  have hevent : ∀ᶠ n in atTop, z p ≤ z (qs n) :=
    (hprodlim.eventually (Ioi_mem_nhds hz)).mono (fun _ h => h.le)
  have hae (ν : Measure ℝ) (hν : ν (Iio 0) = 0) : ∀ᵐ l ∂ν, 0 ≤ l := by
    rw [ae_iff]
    simpa only [not_le, Iio_def] using hν
  have hsquare : triangle (square t) := ⟨ht.1.le, le_rfl, ht.2.le⟩
  have hlow : ∀ᶠ n in atTop, ∀ᵐ l ∂(μ n : Measure ℝ),
      -(6 : ℝ) ≤ spectralEnergyDiff (qs n) p l := by
    filter_upwards [hevent] with n hn
    filter_upwards [hae _ (hsupport n)] with l hl
    exact spectralEnergyDiff_lower (hq n) hp hn hl
  have hlowlim : ∀ᵐ l ∂(ρ : Measure ℝ), -(6 : ℝ) ≤ spectralEnergyDiff (square t) p l := by
    filter_upwards [hae _ hsupportρ] with l hl
    exact spectralEnergyDiff_lower hsquare hp (by simpa [z, square, pow_two] using hz.le) hl
  have hh := WeakLimits.joint_integral_upper_limit_ae hqs hμ (continuous_spectralEnergyDiff p)
    (by norm_num : (0 : ℝ) ≤ 6) hlow hlowlim (e := fun _ => 0) tendsto_const_nhds
    (Eventually.of_forall hint) (Eventually.of_forall hbound)
  have heq : spectralEnergyDiff (square t) p = normalizedDifference t p := by
    funext l
    rw [spectralEnergyDiff_eq, normalizedDifference_eq]
  simpa only [heq] using hh

namespace KBound

lemma exp_neg_le_one {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) ≤ 1 := by
  simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show -u ≤ 0 by linarith)

lemma mul_exp_neg_le_one (u : ℝ) : u*Real.exp (-u) ≤ 1 :=
  (Real.mul_exp_neg_le_exp_neg_one u).trans (exp_neg_le_one (by norm_num : (0 : ℝ) ≤ 1))

/-- The tangent spectral kernel is uniformly bounded even at x=0. -/
theorem abs_k_le_six {l x : ℝ} (hl : 0 ≤ l) (hx : x ∈ Icc 0 (1/2 : ℝ)) :
    |k l x| ≤ 6 := by
  have hxsq : x^2 ≤ 1/4 := by nlinarith [hx.1, hx.2]
  let u := l*x
  let v := l*(1-2*x^2)
  have hu : 0 ≤ u := mul_nonneg hl hx.1
  have hv : 0 ≤ v := mul_nonneg hl (by nlinarith)
  have hvterm : 2*l*x^2 ≤ v := by
    have h := mul_nonneg hl (show 0 ≤ 1-4*x^2 by nlinarith)
    dsimp [v]
    nlinarith
  have hfirst : |(u-1)*Real.exp (-u)| ≤ 2 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have habs : |u-1| ≤ u+1 := by
      rw [abs_le]
      constructor <;> linarith
    calc
      _ ≤ (u+1)*Real.exp (-u) := mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
      _ = u*Real.exp (-u)+Real.exp (-u) := by ring
      _ ≤ 2 := by linarith [mul_exp_neg_le_one u, exp_neg_le_one hu]
  have hprod : (1+2*l*x^2)*Real.exp (-v) ≤ 2 := by
    calc
      _ ≤ (1+v)*Real.exp (-v) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (-v)+v*Real.exp (-v) := by ring
      _ ≤ 2 := by linarith [exp_neg_le_one hv, mul_exp_neg_le_one v]
  have hfour : 0 ≤ 4*x := mul_nonneg (by norm_num) hx.1
  have hsecondnn : 0 ≤ 4*x*(1+2*l*x^2)*Real.exp (-v) :=
    mul_nonneg (mul_nonneg hfour (by positivity)) (Real.exp_pos _).le
  have hsecond : |4*x*(1+2*l*x^2)*Real.exp (-v)| ≤ 4 := by
    rw [abs_of_nonneg hsecondnn]
    calc
      _ = (4*x)*((1+2*l*x^2)*Real.exp (-v)) := by ring
      _ ≤ (4*x)*2 := mul_le_mul_of_nonneg_left hprod hfour
      _ ≤ 4 := by linarith [hx.2]
  unfold k gaussian
  rw [show l*(-x) = -u by dsimp [u]; ring,
    show l*(2*x^2-1) = -v by dsimp [v]; ring]
  have hh := (abs_add_le ((u-1)*Real.exp (-u))
    (4*x*(1+2*l*x^2)*Real.exp (-v))).trans (add_le_add hfirst hsecond)
  norm_num only at hh
  exact hh

/-- Extend the physical kernel continuously to the full product space by
clamping the depth to [0,1/2] and the spectral parameter to [0,∞). -/
noncomputable def clampedK (q : ℝ × ℝ) : ℝ :=
  k (max q.2 0) (min (max q.1 0) (1/2))

theorem continuous_clampedK : Continuous clampedK := by
  unfold clampedK k gaussian
  fun_prop

theorem abs_clampedK_le (q : ℝ × ℝ) : |clampedK q| ≤ 6 := by
  apply abs_k_le_six (le_max_right _ _)
  exact ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩

theorem clampedK_eq {x l : ℝ} (hx : x ∈ Icc 0 (1/2 : ℝ)) (hl : 0 ≤ l) :
    clampedK (x,l) = k l x := by
  simp only [clampedK, max_eq_left hl, max_eq_left hx.1, min_eq_left hx.2]

noncomputable def boundedK : (ℝ × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup clampedK continuous_clampedK
    6 (fun q => by simpa only [Real.norm_eq_abs] using abs_clampedK_le q)

@[simp] theorem boundedK_apply (q : ℝ × ℝ) : boundedK q = clampedK q := rfl

end KBound

def probabilitySpectrum {V : ℝ → ℝ} {ν : Measure ℝ} (hs : gaussianSpectrum V ν) :
    ProbabilityMeasure ℝ := ⟨normalizedSpectrum ν, normalizedSpectrum_probability hs⟩

@[simp] theorem probabilitySpectrum_coe {V : ℝ → ℝ} {ν : Measure ℝ}
    (hs : gaussianSpectrum V ν) : (probabilitySpectrum hs : Measure ℝ) = normalizedSpectrum ν := rfl

/-- The retained origin provides tightness for the normalized realizing spectra.
Prokhorov is applied only after proving a uniform positive exponential moment. -/
theorem normalized_spectral_compactness (V : ℕ → ℝ → ℝ) (ν : ℕ → Measure ℝ)
    (hν : ∀ n, gaussianSpectrum (V n) (ν n)) (qs : ℕ → Param)
    (hq : ∀ n, triangle (qs n)) {t : ℝ} (ht : t ∈ Ioo 0 (1/2 : ℝ))
    (hqs : Tendsto qs atTop (𝓝 (square t)))
    (hmin : ∀ n, familyEnergy (pullbackPotential (V n)) (qs n) ≤
      familyEnergy (pullbackPotential (V n)) (square 0)) :
    ∃ (ρ : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => probabilitySpectrum (hν (φ n))) atTop (𝓝 ρ) ∧
      (ρ : Measure ℝ) (Iio 0) = 0 := by
  let c : ℝ := t^2/4
  have hc : 0 < c := div_pos (sq_pos_of_pos ht.1) (by norm_num)
  have hc1 : c < 1 := by dsimp [c]; nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)]
  have hprodlim : Tendsto (fun n => z (qs n)) atTop (𝓝 (t^2)) := by
    simpa [z, square, pow_two] using hqs.fst_nhds.mul hqs.snd_nhds
  have hevent : ∀ᶠ n in atTop, 2*c ≤ z (qs n) := by
    have hh : 2*c < t^2 := by dsimp [c]; nlinarith [sq_pos_of_pos ht.1]
    exact (hprodlim.eventually (Ioi_mem_nhds hh)).mono (fun _ h => h.le)
  have htail : ∀ᶠ n in atTop,
      (probabilitySpectrum (hν n) : Measure ℝ) (Iio 0) = 0 ∧
      Integrable (fun l => Real.exp (c*l)) (probabilitySpectrum (hν n) : Measure ℝ) ∧
      (∫ l, Real.exp (c*l) ∂(probabilitySpectrum (hν n) : Measure ℝ)) ≤ 1/(2*c) := by
    filter_upwards [hevent] with n hn
    refine ⟨normalizedSpectrum_nonnegative (hν n), ?_, ?_⟩
    · simpa only [probabilitySpectrum_coe, gaussian, mul_comm] using
        normalizedSpectrum_exp_integrable (hν n) hc1
    · have hscaled : familyEnergy (fun x => (spectrumMass (ν n))⁻¹ * pullbackPotential (V n) x) (qs n) ≤
          familyEnergy (fun x => (spectrumMass (ν n))⁻¹ * pullbackPotential (V n) x) (square 0) := by
        rw [familyEnergy_const_mul, familyEnergy_const_mul]
        exact mul_le_mul_of_nonneg_left (hmin n) (inv_nonneg.mpr (spectrumMass_pos (hν n)).le)
      have hmoment := derivative_moment_bound
        (fun u hu => normalizedSpectrum_potential_hasDerivAt (hν n) hu)
        (fun u hu => ⟨(normalizedSpectrum_g_pos (hν n) (by linarith : u < 1)).le,
          normalizedSpectrum_g_le_one (hν n) hu⟩)
        (fun u hu => (normalizedSpectrum_g_pos (hν n) hu).le)
        (normalizedSpectrum_g_monotoneOn (hν n)) (hq n) hscaled hc hn
      simpa only [probabilitySpectrum_coe, gaussian, mul_comm] using hmoment
  obtain ⟨ρ, φ, hφ, hlim, hsupport, _, _⟩ :=
    Tightness.exists_exp_moment_subseq_eventually (fun n => probabilitySpectrum (hν n)) hc htail
  exact ⟨ρ, φ, hφ, hlim, hsupport⟩

/-- Compactness and all lower-product energy inequalities, directly from the
retained-square hypothesis and the realizing spectra. -/
theorem realizing_energy_limit (hspec : SpectralRepresentation)
    {Ω : Set Param} (hΩ : Ω ⊆ domain) {b : ℝ} (hb : b ∈ Ioo 0 (1/2 : ℝ))
    (hdiag : square '' Icc 0 b ⊆ Ω) {t : ℝ} (ht : t ∈ Ioc 0 b)
    (qs : ℕ → Param) (hq : ∀ n, qs n ∈ restrictedRealizable Ω)
    (hqs : Tendsto qs atTop (𝓝 (square t))) :
    ∃ (V : ℕ → ℝ → ℝ) (ν : ℕ → Measure ℝ) (hν : ∀ n, gaussianSpectrum (V n) (ν n))
      (ρ : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, isMinOn (pullbackPotential (V n)) Ω (qs n)) ∧
      Tendsto (fun n => probabilitySpectrum (hν (φ n))) atTop (𝓝 ρ) ∧
      (ρ : Measure ℝ) (Iio 0) = 0 ∧
      ∀ p ∈ Ω, z p < t^2 → Integrable (normalizedDifference t p) (ρ : Measure ℝ) ∧
        (∫ l, normalizedDifference t p l ∂(ρ : Measure ℝ)) ≤ 0 := by
  classical
  choose V hV hmin using hq
  choose ν hν using fun n => hspec (V n) (hV n)
  have htriangle (n : ℕ) : triangle (qs n) := hΩ (hmin n).1
  have ht' : t ∈ Ioo 0 (1/2 : ℝ) := ⟨ht.1, ht.2.trans_lt hb.2⟩
  have hzero : square 0 ∈ Ω := hdiag ⟨0, ⟨le_rfl, hb.1.le⟩, rfl⟩
  obtain ⟨ρ, φ, hφ, hlim, hsupport⟩ :=
    normalized_spectral_compactness V ν hν qs htriangle ht' hqs (fun n => (hmin n).2 _ hzero)
  refine ⟨V, ν, hν, ρ, φ, hφ, hmin, hlim, hsupport, ?_⟩
  intro p hp hz
  apply energy_comparison_limit (fun n => probabilitySpectrum (hν (φ n))) hlim
    (fun n => normalizedSpectrum_nonnegative (hν (φ n))) hsupport (qs ∘ φ)
    (fun n => htriangle (φ n)) ht' (hqs.comp hφ.tendsto_atTop) (hΩ hp) hz
  · intro n
    exact normalizedSpectrum_energyDiff_integrable (hν (φ n)) (htriangle (φ n)) (hΩ hp)
  · intro n
    change (∫ l, spectralEnergyDiff (qs (φ n)) p l ∂normalizedSpectrum (ν (φ n))) ≤ 0
    rw [normalizedSpectrum_integral_energyDiff (hν (φ n)) (htriangle (φ n)) (hΩ hp)]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (spectrumMass_pos (hν (φ n))).le)
      (sub_nonpos.mpr ((hmin (φ n)).2 p hp))

/-- Derivative of the normalized square energy. -/
theorem primitive_square_hasDerivAt (l s : ℝ) :
    HasDerivAt (fun x => familyEnergy (expPrimitive l) (square x))
      (-4 * radial s l) s := by
  have hn := (expPrimitive_hasDerivAt l (-s)).comp (h := fun x : ℝ => -x) s (hasDerivAt_id s).neg
  have hz := (expPrimitive_hasDerivAt l (s^2)).comp (h := fun x : ℝ => x^2) s ((hasDerivAt_id s).pow 2)
  have hq := (expPrimitive_hasDerivAt l (2*s^2-1)).comp (h := fun x : ℝ => 2*x^2-1) s
    (((hasDerivAt_id s).pow 2).const_mul 2 |>.sub_const 1)
  have hh := (((((hn.const_mul 2).add (hn.const_mul 2)).add (hz.const_mul 4)).add hq).add hq)
  convert hh using 1
  · unfold familyEnergy Foundation.depthEnergy square
    ext x
    dsimp
    rw [← pow_two]
  · dsimp [radial]
    ring

/-- The continuous extension of the left square-energy difference quotient. -/
def radialAverage (s t l : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, -4 * radial (s + v*(t-s)) l

theorem continuous_radialAverage (t : ℝ) :
    Continuous (fun q : ℝ × ℝ => radialAverage q.1 t q.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
  · unfold radial gaussian
    fun_prop
  · exact continuous_const

theorem radialAverage_same (t l : ℝ) : radialAverage t t l = -4 * radial t l := by
  simp [radialAverage]

theorem radialAverage_mul (s t l : ℝ) :
    (t-s)*radialAverage s t l = normalizedDifference t (square s) l := by
  have hd (v : ℝ) :
      HasDerivAt (fun v => familyEnergy (expPrimitive l) (square (s + v*(t-s))))
        ((t-s)*(-4*radial (s+v*(t-s)) l)) v := by
    convert (primitive_square_hasDerivAt l (s+v*(t-s))).comp v
      (((hasDerivAt_id v).mul_const (t-s)).const_add s) using 1
    · rfl
    · ring
  have hi : IntervalIntegrable (fun v => (t-s)*(-4*radial (s+v*(t-s)) l)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold radial gaussian
    fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) hi
  unfold radialAverage
  rw [← intervalIntegral.integral_const_mul, normalizedDifference_eq]
  simpa only [zero_mul, add_zero, one_mul, show s+(t-s)=t by ring] using hh

theorem radialAverage_eq_div {s t : ℝ} (hst : s < t) (l : ℝ) :
    radialAverage s t l = normalizedDifference t (square s) l / (t-s) := by
  apply (eq_div_iff (sub_ne_zero.mpr hst.ne')).mpr
  rw [mul_comm, radialAverage_mul]

theorem radial_le_one {u l : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l) : radial u l ≤ 1 := by
  have he : gaussian l (-u) ≤ 1 := by
    unfold gaussian
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hl (neg_nonpos.mpr hu))
  have he1 : 0 < gaussian l (u^2) := Real.exp_pos _
  have he2 : 0 < gaussian l (2*u^2-1) := Real.exp_pos _
  unfold radial
  nlinarith

theorem radialAverage_lower {s t l : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hl : 0 ≤ l) :
    -4 ≤ radialAverage s t l := by
  have hi : IntervalIntegrable (fun v => -4*radial (s+v*(t-s)) l) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold radial gaussian
    fun_prop
  have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (-4 : ℝ)) volume 0 1) hi
    (fun v hv => show (-4 : ℝ) ≤ -4*radial (s+v*(t-s)) l by
      have hu : 0 ≤ s+v*(t-s) := add_nonneg hs (mul_nonneg hv.1 (sub_nonneg.mpr hst))
      linarith [radial_le_one hu hl])
  simpa [radialAverage] using hh

theorem spectrum_ae_nonneg (ρ : Measure ℝ) (hρ : ρ (Iio 0) = 0) :
    ∀ᵐ l ∂ρ, 0 ≤ l := by
  rw [ae_iff]
  simpa only [Set.Iio, not_le] using hρ

theorem integrable_gaussian_nonpositive (ρ : ProbabilityMeasure ℝ)
    (hρ : (ρ : Measure ℝ) (Iio 0) = 0) {u : ℝ} (hu : u ≤ 0) :
    Integrable (fun l => gaussian l u) (ρ : Measure ℝ) := by
  apply (integrable_const (1 : ℝ)).mono'
  · unfold gaussian
    exact (by fun_prop : Continuous (fun l : ℝ => Real.exp (l*u))).aestronglyMeasurable
  · filter_upwards [spectrum_ae_nonneg (ρ : Measure ℝ) hρ] with l hl
    unfold gaussian
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hl hu)

/-- Retained shallower squares force the radial comparison and its endpoint
exponential moment. No derivative/exponential-moment bound is assumed at the endpoint. -/
theorem radial_limit_from_square_comparisons (ρ : ProbabilityMeasure ℝ)
    (hρ : (ρ : Measure ℝ) (Iio 0) = 0) {t : ℝ} (ht : t ∈ Ioo 0 (1/2 : ℝ))
    (hcomparisons : ∀ s ∈ Ioo 0 t,
      Integrable (normalizedDifference t (square s)) (ρ : Measure ℝ) ∧
      (∫ l, normalizedDifference t (square s) l ∂(ρ : Measure ℝ)) ≤ 0) :
    Integrable (fun l => gaussian l (t^2)) (ρ : Measure ℝ) ∧
      0 ≤ (∫ l, radial t l ∂(ρ : Measure ℝ)) := by
  obtain ⟨ss, _, hss, hlim⟩ := exists_seq_strictMono_tendsto' ht.1
  have hnonneg := spectrum_ae_nonneg (ρ : Measure ℝ) hρ
  have hInt : ∀ᶠ n in atTop,
      Integrable (fun l => radialAverage (ss n) t l) (ρ : Measure ℝ) := by
    apply Eventually.of_forall
    intro n
    simpa only [radialAverage_eq_div (hss n).2] using
      (hcomparisons (ss n) (hss n)).1.div_const (t-ss n)
  have hBound : ∀ᶠ n in atTop,
      (∫ l, radialAverage (ss n) t l ∂(ρ : Measure ℝ)) ≤ (0 : ℝ) := by
    apply Eventually.of_forall
    intro n
    simp only [radialAverage_eq_div (hss n).2, integral_div]
    exact div_nonpos_of_nonpos_of_nonneg (hcomparisons (ss n) (hss n)).2 (sub_nonneg.mpr (hss n).2.le)
  have hLower : ∀ᶠ n in atTop, ∀ᵐ l ∂(ρ : Measure ℝ), (-4 : ℝ) ≤ radialAverage (ss n) t l := by
    apply Eventually.of_forall
    intro n
    filter_upwards [hnonneg] with l hl
    exact radialAverage_lower (hss n).1.le (hss n).2.le hl
  have hLowerlim : ∀ᵐ l ∂(ρ : Measure ℝ), (-4 : ℝ) ≤ radialAverage t t l := by
    filter_upwards [hnonneg] with l hl
    exact radialAverage_lower ht.1.le le_rfl hl
  obtain ⟨hAvgInt, hAvgBound⟩ := WeakLimits.joint_integral_upper_limit_ae
    hlim (tendsto_const_nhds : Tendsto (fun _ : ℕ => ρ) atTop (𝓝 ρ))
    (continuous_radialAverage t) (by norm_num : (0 : ℝ) ≤ 4)
    hLower hLowerlim (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) hInt hBound
  simp only [radialAverage_same] at hAvgInt hAvgBound
  have hRadInt : Integrable (radial t) (ρ : Measure ℝ) := by
    have hh := hAvgInt.div_const (-4)
    simpa using hh
  have hSign : 0 ≤ (∫ l, radial t l ∂(ρ : Measure ℝ)) := by
    rw [integral_const_mul] at hAvgBound
    linarith
  refine ⟨?_, hSign⟩
  have hneg := integrable_gaussian_nonpositive ρ hρ (neg_nonpos.mpr ht.1.le)
  have hother := integrable_gaussian_nonpositive ρ hρ (u := 2*t^2-1) (by nlinarith [ht.1, ht.2])
  have hh := ((hneg.sub (hother.const_mul (2*t))).sub hRadInt).div_const (2*t)
  convert hh using 1
  ext l
  dsimp [radial]
  field_simp [ne_of_gt ht.1]
  ring


/-- The bounded tangential kernel passes through the joint weak limit. -/
theorem tangent_comparison_limit (μ : ℕ → ProbabilityMeasure ℝ) {ρ : ProbabilityMeasure ℝ}
    (hμ : Tendsto μ atTop (𝓝 ρ)) (hsupport : ∀ n, (μ n : Measure ℝ) (Iio 0) = 0)
    (hsupportρ : (ρ : Measure ℝ) (Iio 0) = 0) (cs : ℕ → ℝ)
    (hc : ∀ n, cs n ∈ Icc 0 (1/2 : ℝ)) {t : ℝ} (ht : t ∈ Icc 0 (1/2 : ℝ))
    (hcs : Tendsto cs atTop (𝓝 t))
    (hbound : ∀ n, (∫ l, k l (cs n) ∂(μ n : Measure ℝ)) ≤ 0) :
    (∫ l, k l t ∂(ρ : Measure ℝ)) ≤ 0 := by
  have hh := WeakLimits.joint_integral_tendsto hcs hμ KBound.boundedK
  have heq (n : ℕ) :
      (∫ l, KBound.boundedK (cs n,l) ∂(μ n : Measure ℝ)) =
        ∫ l, k l (cs n) ∂(μ n : Measure ℝ) := by
    apply integral_congr_ae
    filter_upwards [spectrum_ae_nonneg (μ n : Measure ℝ) (hsupport n)] with l hl
    exact KBound.clampedK_eq (hc n) hl
  have heqρ : (∫ l, KBound.boundedK (t,l) ∂(ρ : Measure ℝ)) =
      ∫ l, k l t ∂(ρ : Measure ℝ) := by
    apply integral_congr_ae
    filter_upwards [spectrum_ae_nonneg (ρ : Measure ℝ) hsupportρ] with l hl
    exact KBound.clampedK_eq ht hl
  rw [heqρ] at hh
  exact le_of_tendsto (hh.congr' (Eventually.of_forall heq)) (Eventually.of_forall hbound)

/-! Tangential two-step mean-value argument. -/

def tangentH (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  x*g (-x) - 2*x^2*g (2*x^2-1)

def tangentK (g j : ℝ → ℝ) (x : ℝ) : ℝ :=
  x*j (-x) - g (-x) + 4*x*g (2*x^2-1) + 8*x^3*j (2*x^2-1)

def tangentEnergy (f : ℝ → ℝ) (z b : ℝ) : ℝ :=
  2*f (-(z/b)) + 2*f (-b) + 4*f z + f (2*(z/b)^2-1) + f (2*b^2-1)

lemma tangent_arguments {x : ℝ} (h0 : 0 ≤ x) (hh : x ≤ 1/2) :
    -x < 1 ∧ 2*x^2-1 < 1 := by
  have hsq := mul_nonneg h0 (sub_nonneg.mpr hh)
  constructor <;> nlinarith

lemma tangentH_hasDerivAt {g j : ℝ → ℝ}
    (hg : ∀ u < 1, HasDerivAt g (j u) u) {x : ℝ}
    (h0 : 0 ≤ x) (hh : x ≤ 1/2) :
    HasDerivAt (tangentH g) (-tangentK g j x) x := by
  obtain ⟨hn, hq⟩ := tangent_arguments h0 hh
  have hi := hasDerivAt_id x
  have hgn := (hg (-x) hn).comp (h := fun v : ℝ => -v) x hi.neg
  have hgq := (hg (2*x^2-1) hq).comp (h := fun v : ℝ => 2*v^2-1) x (((hi.pow 2).const_mul 2).sub_const 1)
  convert (hi.mul hgn).sub (((hi.pow 2).const_mul 2).mul hgq) using 1
  · rfl
  · dsimp [tangentK]
    ring

lemma tangentEnergy_hasDerivAt {f g : ℝ → ℝ}
    (hf : ∀ u < 1, HasDerivAt f (g u) u) {z b : ℝ}
    (hb : b ≠ 0) (hb0 : 0 ≤ b) (hbhalf : b ≤ 1/2)
    (ha0 : 0 ≤ z/b) (hahalf : z/b ≤ 1/2) :
    HasDerivAt (tangentEnergy f z)
      ((2/b)*(tangentH g (z/b)-tangentH g b)) b := by
  obtain ⟨hbn, hbq⟩ := tangent_arguments hb0 hbhalf
  obtain ⟨han, haq⟩ := tangent_arguments ha0 hahalf
  have hi := hasDerivAt_id b
  have ha := (hasDerivAt_const b z).div hi hb
  have h1 := ((hf (-(z/b)) han).comp (h := fun v : ℝ => -(z/v)) b ha.neg).const_mul 2
  have h2 := ((hf (-b) hbn).comp (h := fun v : ℝ => -v) b hi.neg).const_mul 2
  have h3 := hasDerivAt_const b (4*f z)
  have h4 := (hf (2*(z/b)^2-1) haq).comp (h := fun v : ℝ => 2*(z/v)^2-1) b (((ha.pow 2).const_mul 2).sub_const 1)
  have h5 := (hf (2*b^2-1) hbq).comp (h := fun v : ℝ => 2*v^2-1) b (((hi.pow 2).const_mul 2).sub_const 1)
  convert (((h1.add h2).add h3).add h4).add h5 using 1
  · rfl
  · dsimp [tangentH]
    field_simp
    ring

lemma tangent_comparison {f g j : ℝ → ℝ}
    (hf : ∀ u < 1, HasDerivAt f (g u) u)
    (hg : ∀ u < 1, HasDerivAt g (j u) u)
    {p : Param} (hp : triangle p) (ha : 0 < p.1) (hab : p.1 < p.2)
    (he : familyEnergy f p ≤ familyEnergy f (square (Real.sqrt (p.1*p.2)))) :
    ∃ c ∈ Ioo p.1 p.2, tangentK g j c ≤ 0 := by
  let z := p.1*p.2
  let u := Real.sqrt z
  have hb : 0 < p.2 := ha.trans hab
  have hz : 0 < z := mul_pos ha hb
  have hu : 0 < u := Real.sqrt_pos.mpr hz
  have hu2 : u^2 = z := Real.sq_sqrt hz.le
  have hau : p.1 < u := by
    dsimp [z] at hu2
    nlinarith [mul_pos ha (sub_pos.mpr hab)]
  have hub : u < p.2 := by
    dsimp [z] at hu2
    nlinarith [mul_pos hb (sub_pos.mpr hab)]
  have hdiv (v : ℝ) (hv : v ∈ Icc u p.2) : 0 < z/v ∧ z/v ≤ u := by
    have hvpos : 0 < v := hu.trans_le hv.1
    refine ⟨div_pos hz hvpos, (div_le_iff₀ hvpos).mpr ?_⟩
    nlinarith [hu2, mul_nonneg hu.le (sub_nonneg.mpr hv.1)]
  have hpath (v : ℝ) (hv : v ∈ Icc u p.2) :
      HasDerivAt (tangentEnergy f z) ((2/v)*(tangentH g (z/v)-tangentH g v)) v :=
    tangentEnergy_hasDerivAt hf (hu.trans_le hv.1).ne' (hu.trans_le hv.1).le
      (hv.2.trans hp.2.2) (hdiv v hv).1.le
      ((hdiv v hv).2.trans (hub.le.trans hp.2.2))
  have hzu : z/u = u := (div_eq_iff hu.ne').mpr (by nlinarith [hu2])
  have hzb : z/p.2 = p.1 := by dsimp [z]; field_simp
  have hEbot : tangentEnergy f z u = familyEnergy f (square u) := by
    unfold tangentEnergy familyEnergy Foundation.depthEnergy square
    simp only [hzu]
    rw [← pow_two, hu2]
  have hEtop : tangentEnergy f z p.2 = familyEnergy f p := by
    unfold tangentEnergy familyEnergy Foundation.depthEnergy
    rw [hzb]
  have henergy : tangentEnergy f z p.2 ≤ tangentEnergy f z u := by
    rw [hEtop, hEbot]
    exact he
  obtain ⟨v, hv, heq⟩ := exists_hasDerivAt_eq_slope (tangentEnergy f z)
    (fun v => (2/v)*(tangentH g (z/v)-tangentH g v)) hub
    (fun v hv => (hpath v hv).continuousAt.continuousWithinAt)
    (fun v hv => hpath v ⟨hv.1.le, hv.2.le⟩)
  have hvpos : 0 < v := hu.trans hv.1
  have hcoef : 0 < 2/v := div_pos (by norm_num) hvpos
  have hnonpos : (2/v)*(tangentH g (z/v)-tangentH g v) ≤ 0 := by
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr henergy) (sub_pos.mpr hub).le
  have hH : tangentH g (z/v) ≤ tangentH g v := by nlinarith
  have hav : p.1 < z/v := by
    apply (lt_div_iff₀ hvpos).mpr
    dsimp [z]
    exact mul_lt_mul_of_pos_left hv.2 ha
  have hAv : z/v < v := by
    apply (div_lt_iff₀ hvpos).mpr
    nlinarith [hu2, mul_pos (sub_pos.mpr hv.1) (show 0 < v+u by positivity)]
  have hHder (x : ℝ) (hx : x ∈ Icc (z/v) v) :
      HasDerivAt (tangentH g) (-tangentK g j x) x :=
    tangentH_hasDerivAt hg ((ha.trans hav).le.trans hx.1)
      (hx.2.trans (hv.2.le.trans hp.2.2))
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (tangentH g)
    (fun x => -tangentK g j x) hAv
    (fun x hx => (hHder x hx).continuousAt.continuousWithinAt)
    (fun x hx => hHder x ⟨hx.1.le, hx.2.le⟩)
  refine ⟨c, ⟨hav.trans hc.1, hc.2.trans hv.2⟩, ?_⟩
  have hratio : 0 ≤ (tangentH g v-tangentH g (z/v))/(v-z/v) :=
    div_nonneg (sub_nonneg.mpr hH) (sub_pos.mpr hAv).le
  linarith

lemma tangent_k_expansion (l c : ℝ) :
    k l c = c*(l*gaussian l (-c)) - gaussian l (-c) +
      (4*c)*gaussian l (2*c^2-1) + (8*c^3)*(l*gaussian l (2*c^2-1)) := by
  unfold k
  ring

lemma normalizedSpectrum_k_integrable {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1/2) :
    Integrable (fun l => k l c) (normalizedSpectrum nu) := by
  obtain ⟨hn, hq⟩ := tangent_arguments hc0 hc
  have i1 : Integrable (fun l => l*gaussian l (-c)) (normalizedSpectrum nu) := by
    simpa using normalizedSpectrum_moment_integrable hs hn 1
  have i2 : Integrable (fun l => l*gaussian l (2*c^2-1)) (normalizedSpectrum nu) := by
    simpa using normalizedSpectrum_moment_integrable hs hq 1
  simp_rw [tangent_k_expansion]
  exact (((i1.const_mul c).sub (normalizedSpectrum_exp_integrable hs hn)).add
    ((normalizedSpectrum_exp_integrable hs hq).const_mul (4*c))).add (i2.const_mul (8*c^3))

lemma normalizedSpectrum_integral_k {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1/2) :
    (∫ l, k l c ∂normalizedSpectrum nu) =
      tangentK (fun x => ∫ l, gaussian l x ∂normalizedSpectrum nu)
        (fun x => ∫ l, l*gaussian l x ∂normalizedSpectrum nu) c := by
  obtain ⟨hn, hq⟩ := tangent_arguments hc0 hc
  have i1 : Integrable (fun l => l*gaussian l (-c)) (normalizedSpectrum nu) := by
    simpa using normalizedSpectrum_moment_integrable hs hn 1
  have i2 : Integrable (fun l => l*gaussian l (2*c^2-1)) (normalizedSpectrum nu) := by
    simpa using normalizedSpectrum_moment_integrable hs hq 1
  have i3 : Integrable (fun l => c*(l*gaussian l (-c)) - gaussian l (-c))
      (normalizedSpectrum nu) := (i1.const_mul c).sub (normalizedSpectrum_exp_integrable hs hn)
  have i4 : Integrable (fun l => c*(l*gaussian l (-c)) - gaussian l (-c) +
      (4*c)*gaussian l (2*c^2-1)) (normalizedSpectrum nu) :=
    i3.add ((normalizedSpectrum_exp_integrable hs hq).const_mul (4*c))
  simp_rw [tangent_k_expansion]
  rw [integral_add i4 (i2.const_mul (8*c^3)),
    integral_add i3 ((normalizedSpectrum_exp_integrable hs hq).const_mul (4*c)),
    integral_sub (i1.const_mul c) (normalizedSpectrum_exp_integrable hs hn)]
  simp only [integral_const_mul, tangentK]

lemma normalizedSpectrum_tangent_strict {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {p : Param} (hp : triangle p)
    (ha : 0 < p.1) (hab : p.1 < p.2)
    (he : familyEnergy (pullbackPotential V) p ≤
      familyEnergy (pullbackPotential V) (square (Real.sqrt (p.1*p.2)))) :
    ∃ c ∈ Ioo p.1 p.2, (∫ l, k l c ∂normalizedSpectrum nu) ≤ 0 := by
  have hnenergy : familyEnergy (fun x => (spectrumMass nu)⁻¹ * pullbackPotential V x) p ≤
      familyEnergy (fun x => (spectrumMass nu)⁻¹ * pullbackPotential V x)
        (square (Real.sqrt (p.1*p.2))) := by
    rw [familyEnergy_const_mul, familyEnergy_const_mul]
    exact mul_le_mul_of_nonneg_left he (inv_pos.mpr (spectrumMass_pos hs)).le
  obtain ⟨c, hc, hk⟩ := tangent_comparison
    (fun _ hu => normalizedSpectrum_potential_hasDerivAt hs hu)
    (fun _ hu => normalizedSpectrum_g_hasDerivAt hs hu) hp ha hab hnenergy
  refine ⟨c, hc, ?_⟩
  rw [normalizedSpectrum_integral_k hs (ha.trans hc.1).le (hc.2.le.trans hp.2.2)]
  exact hk

lemma normalizedSpectrum_tangent {V : ℝ → ℝ} {nu : Measure ℝ}
    (hs : gaussianSpectrum V nu) {p : Param} (hp : triangle p)
    (hab : p.1 < p.2)
    (he : familyEnergy (pullbackPotential V) p ≤
      familyEnergy (pullbackPotential V) (square (Real.sqrt (p.1*p.2)))) :
    ∃ c ∈ Icc p.1 p.2, (∫ l, k l c ∂normalizedSpectrum nu) ≤ 0 := by
  rcases eq_or_lt_of_le hp.1 with ha | ha
  · refine ⟨0, ⟨ha.ge, hp.1.trans hp.2.1⟩, ?_⟩
    let := normalizedSpectrum_probability hs
    simp [k, gaussian]
  · obtain ⟨c, hc, hk⟩ := normalizedSpectrum_tangent_strict hs hp ha hab he
    exact ⟨c, ⟨hc.1.le, hc.2.le⟩, hk⟩


end A18

/-- PD-A18: normalized spectra of constrained off-diagonal minimizers have a
probability weak limit satisfying the radial, tangential, and energy comparisons. -/
theorem a18 : a18Spec := by
  intro hspec Ω _hclosed hΩ b hb hdiag t ht qs hq hqs
  obtain ⟨V, ν, hν, ρ, φ, hφ, hmin, hμ, hsupport, henergy⟩ :=
    A18.realizing_energy_limit hspec hΩ hb hdiag ht qs (fun n => (hq n).1) hqs
  have htriangle (n : ℕ) : triangle (qs n) := hΩ (hmin n).1
  have ht' : t ∈ Ioo 0 (1/2 : ℝ) := ⟨ht.1, ht.2.trans_lt hb.2⟩
  have hsquare (n : ℕ) : square (Real.sqrt ((qs n).1*(qs n).2)) ∈ Ω := by
    apply hdiag
    refine ⟨Real.sqrt ((qs n).1*(qs n).2), ⟨Real.sqrt_nonneg _, ?_⟩, rfl⟩
    have hznonneg : 0 ≤ (qs n).1*(qs n).2 :=
      mul_nonneg (htriangle n).1 ((htriangle n).1.trans (htriangle n).2.1)
    have hz := (hq n).2.2
    change (qs n).1*(qs n).2 ≤ b^2 at hz
    nlinarith [Real.sq_sqrt hznonneg, Real.sqrt_nonneg ((qs n).1*(qs n).2), hb.1]
  have htangent (n : ℕ) : ∃ c ∈ Icc (qs n).1 (qs n).2,
      (∫ l, k l c ∂A18.normalizedSpectrum (ν n)) ≤ 0 :=
    A18.normalizedSpectrum_tangent (hν n) (htriangle n) (hq n).2.1 ((hmin n).2 _ (hsquare n))
  choose cs hcs hkc using htangent
  have hcsbound (n : ℕ) : cs n ∈ Icc 0 (1/2 : ℝ) :=
    ⟨(htriangle n).1.trans (hcs n).1, (hcs n).2.trans (htriangle n).2.2⟩
  have hcslim : Tendsto cs atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa [square] using hqs.fst_nhds)
      (by simpa [square] using hqs.snd_nhds)
      (fun n => (hcs n).1) (fun n => (hcs n).2)
  have hk := A18.tangent_comparison_limit (fun n => A18.probabilitySpectrum (hν (φ n))) hμ
    (fun n => A18.normalizedSpectrum_nonnegative (hν (φ n))) hsupport (cs ∘ φ)
    (fun n => hcsbound (φ n)) ⟨ht'.1.le, ht'.2.le⟩ (hcslim.comp hφ.tendsto_atTop)
    (fun n => hkc (φ n))
  have hradial := A18.radial_limit_from_square_comparisons ρ hsupport ht' (by
    intro s hs
    apply henergy (square s) (hdiag ⟨s, ⟨hs.1.le, hs.2.le.trans ht.2⟩, rfl⟩)
    change s*s < t^2
    nlinarith [mul_pos (sub_pos.mpr hs.2) (show 0 < t+s by linarith [ht.1, hs.1])])
  exact ⟨(ρ : Measure ℝ), inferInstance, hsupport, hradial.1, hradial.2, hk,
    fun p hp hz => (henergy p hp hz).2⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain

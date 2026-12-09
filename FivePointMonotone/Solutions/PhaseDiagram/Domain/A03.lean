import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain
open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace A03

variable {V : ℝ → ℝ} {ν : Measure ℝ} {a b t : ℝ}

/-- Spectral moments as functions of the inner product. -/
private def M (ν : Measure ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ l, l ^ n * gaussian l t ∂ν

private lemma spectral_nonneg (hν : gaussianSpectrum V ν) : ∀ᵐ l ∂ν, 0 ≤ l := by
  rw [ae_iff]
  simpa only [not_le, Iio] using hν.1

private lemma integrand_mono {l s : ℝ} (n : ℕ) (hl : 0 ≤ l) (hst : s ≤ t) :
    l ^ n * gaussian l s ≤ l ^ n * gaussian l t :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hl))
    (pow_nonneg hl n)

private lemma moment_pos (hν : gaussianSpectrum V ν) (n : ℕ) (ht : t < 1) :
    0 < M ν n t := by
  refine (integral_pos_iff_support_of_nonneg_ae ?_ (hν.2.2.1 t ht n)).mpr
    (measure_pos_of_superset ?_ hν.2.1)
  · filter_upwards [spectral_nonneg hν] with l hl
    exact mul_nonneg (pow_nonneg hl n) (Real.exp_pos _).le
  · intro l hl
    exact (mul_pos (pow_pos (show 0 < l from hl) n) (Real.exp_pos (l * t))).ne'

private lemma moment_mono (hν : gaussianSpectrum V ν) (n : ℕ) {s : ℝ} (hst : s ≤ t)
    (ht : t < 1) : M ν n s ≤ M ν n t := by
  apply integral_mono_ae (hν.2.2.1 s (hst.trans_lt ht) n) (hν.2.2.1 t ht n)
  filter_upwards [spectral_nonneg hν] with l hl using integrand_mono n hl hst

/-- Taking a slightly larger inner product gives an integrable majorant for the
next derivative, uniformly on a neighborhood of the original argument. -/
private lemma moment_deriv (hν : gaussianSpectrum V ν) (n : ℕ) (ht : t < 1) :
    HasDerivAt (M ν n) (M ν (n + 1) t) t := by
  obtain ⟨u, htu, hu⟩ := exists_between ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s l : ℝ => l ^ n * gaussian l s)
    (F' := fun s l : ℝ => l ^ (n + 1) * gaussian l s)
    (Iio_mem_nhds htu) ?_ (hν.2.2.1 t ht n) (hν.2.2.1 t ht (n+1)).aestronglyMeasurable
    ?_ (hν.2.2.1 u hu (n+1)) ?_).2
  · filter_upwards [Iio_mem_nhds ht] with s hs using (hν.2.2.1 s hs n).aestronglyMeasurable
  · filter_upwards [spectral_nonneg hν] with l hl
    intro s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ l ^ (n+1) * gaussian l s from
      mul_nonneg (pow_nonneg hl _) (Real.exp_pos _).le)]
    exact integrand_mono _ hl (le_of_lt hs)
  · exact Eventually.of_forall fun l s _ =>
      (((hasDerivAt_id' s).const_mul l).exp.const_mul (l ^ n)).congr_deriv
        (by unfold gaussian; rw [pow_succ]; ring)

private lemma pullback_deriv (hν : gaussianSpectrum V ν) (ht : t < 1) :
    HasDerivAt (pullbackPotential V) (M ν 1 t) t := by
  refine (moment_deriv hν 0 ht).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds ht] with s hs
  simpa only [M, pow_zero, one_mul] using hν.2.2.2 s hs

private lemma in_unit (ha : a ∈ Icc (0 : ℝ) (1 / 2)) : |a| < 1 := by
  rw [abs_of_nonneg ha.1]
  exact ha.2.trans_lt (by norm_num)

private lemma neg_arg (ha : |a| < 1) : -a < 1 :=
  (neg_le_abs a).trans_lt ha

private lemma cross_arg (ha : |a| < 1) (hb : |b| < 1) : a * b < 1 := by
  apply lt_of_abs_lt
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hb.le (abs_nonneg a)).trans_lt (by simpa using ha)

private lemma pair_arg (ha : |a| < 1) : 2 * a ^ 2 - 1 < 1 := by
  nlinarith [cross_arg ha ha]

private def grad (ν : Measure ℝ) (a b : ℝ) : ℝ :=
  -2 * M ν 1 (-a) + 4 * b * M ν 1 (a * b) + 4 * a * M ν 1 (2 * a ^ 2 - 1)

set_option maxHeartbeats 500000 in
/-- Chain rule for both depths. The larger open square also covers derivatives
of derivatives at the edges of the physical square. -/
private lemma energy_deriv (hν : gaussianSpectrum V ν)
    {x da db : ℝ} {f g : ℝ → ℝ} (df : HasDerivAt f da x) (dg : HasDerivAt g db x)
    (ha : |f x| < 1) (hb : |g x| < 1) :
    HasDerivAt (fun y => familyEnergy (pullbackPotential V) (f y, g y))
      (grad ν (f x) (g x) * da + grad ν (g x) (f x) * db) x := by
  have d₁ := ((pullback_deriv hν (neg_arg ha)).comp x df.fun_neg).const_mul 2
  have d₂ := ((pullback_deriv hν (neg_arg hb)).comp x dg.fun_neg).const_mul 2
  have d₃ := ((pullback_deriv hν (cross_arg ha hb)).comp x (df.fun_mul dg)).const_mul 4
  have d₄ := (pullback_deriv hν (pair_arg ha)).comp x (((df.fun_pow 2).const_mul 2).sub_const 1)
  have d₅ := (pullback_deriv hν (pair_arg hb)).comp x (((dg.fun_pow 2).const_mul 2).sub_const 1)
  refine ((((d₁.fun_add d₂).fun_add d₃).fun_add d₄).fun_add d₅).congr_deriv ?_
  simp only [grad, mul_comm (g x) (f x), Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private lemma first_deriv (hν : gaussianSpectrum V ν) (ha : |a| < 1) (hb : |b| < 1) :
    HasDerivAt (fun x => familyEnergy (pullbackPotential V) (x,b)) (grad ν a b) a := by
  simpa only [mul_one, mul_zero, add_zero] using
    energy_deriv hν (hasDerivAt_id' a) (hasDerivAt_const a b) ha hb

private lemma dA_eq (hν : gaussianSpectrum V ν) (ha : |a| < 1) (hb : |b| < 1) :
    dA (familyEnergy (pullbackPotential V)) (a,b) = grad ν a b :=
  (first_deriv hν ha hb).deriv

private lemma dB_eq (hν : gaussianSpectrum V ν) (ha : |a| < 1) (hb : |b| < 1) :
    dB (familyEnergy (pullbackPotential V)) (a,b) = grad ν b a := by
  simpa only [dB, mul_one, mul_zero, zero_add] using
    (energy_deriv hν (hasDerivAt_const b a) (hasDerivAt_id' b) ha hb).deriv

private lemma grad_curvature (hν : gaussianSpectrum V ν) (ha : |a| < 1) (hb : |b| < 1) :
    0 < deriv (fun x => grad ν x b) a := by
  have dx := hasDerivAt_id' a
  have d₁ := ((moment_deriv hν 1 (neg_arg ha)).comp a dx.neg).const_mul (-2)
  have d₂ := ((moment_deriv hν 1 (cross_arg ha hb)).comp a (dx.mul_const b)).const_mul (4*b)
  have d₃ := (dx.const_mul 4).fun_mul
    ((moment_deriv hν 1 (pair_arg ha)).comp a (((dx.fun_pow 2).const_mul 2).sub_const 1))
  have hd : HasDerivAt (fun x => grad ν x b)
      (2 * M ν 2 (-a) + 4 * b ^ 2 * M ν 2 (a * b) + 4 * M ν 1 (2 * a ^ 2 - 1) +
        16 * a ^ 2 * M ν 2 (2 * a ^ 2 - 1)) a := by
    refine ((d₁.fun_add d₂).fun_add d₃).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.reduceAdd, pow_one, Function.comp_apply]
    ring
  rw [hd.deriv]
  have := moment_pos hν 2 (neg_arg ha)
  have := moment_pos hν 2 (cross_arg ha hb)
  have := moment_pos hν 1 (pair_arg ha)
  have := moment_pos hν 2 (pair_arg ha)
  positivity

private lemma mixed_curvature (hν : gaussianSpectrum V ν)
    (ha : a ∈ Icc (0 : ℝ) (1/2)) (hb : b ∈ Icc (0 : ℝ) (1/2)) :
    0 < deriv (fun x => grad ν b x) a := by
  have hba := cross_arg (in_unit hb) (in_unit ha)
  have dx := hasDerivAt_id' a
  have d₁ := hasDerivAt_const a (-2 * M ν 1 (-b))
  have d₂ := (dx.const_mul 4).fun_mul ((moment_deriv hν 1 hba).comp a (dx.const_mul b))
  have d₃ := hasDerivAt_const a (4 * b * M ν 1 (2 * b ^ 2 - 1))
  have hd : HasDerivAt (fun x => grad ν b x)
      (4 * M ν 1 (b * a) + 4 * b * a * M ν 2 (b * a)) a := by
    refine ((d₁.fun_add d₂).fun_add d₃).congr_deriv ?_
    simp only [Nat.reduceAdd, Function.comp_apply]
    ring
  rw [hd.deriv]
  have := moment_pos hν 1 hba
  have := moment_pos hν 2 hba
  have := ha.1
  have := hb.1
  positivity

private lemma derivatives_pos (hν : gaussianSpectrum V ν)
    (ha : a ∈ Icc (0 : ℝ) (1/2)) (hb : b ∈ Icc (0 : ℝ) (1/2)) :
    let F := familyEnergy (pullbackPotential V)
    0 < dA (dA F) (a,b) ∧ 0 < dB (dB F) (a,b) ∧ 0 < dA (dB F) (a,b) := by
  let F := familyEnergy (pullbackPotential V)
  have ha' := in_unit ha
  have hb' := in_unit hb
  have na : ∀ᶠ x in 𝓝 a, |x| < 1 := (isOpen_lt continuous_abs continuous_const).mem_nhds ha'
  have nb : ∀ᶠ y in 𝓝 b, |y| < 1 := (isOpen_lt continuous_abs continuous_const).mem_nhds hb'
  have h₁ : (fun x => dA F (x,b)) =ᶠ[𝓝 a] (fun x => grad ν x b) :=
    na.mono fun _ hx => dA_eq hν hx hb'
  have h₂ : (fun y => dB F (a,y)) =ᶠ[𝓝 b] (fun y => grad ν y a) :=
    nb.mono fun _ hy => dB_eq hν ha' hy
  have h₃ : (fun x => dB F (x,b)) =ᶠ[𝓝 a] (fun x => grad ν b x) :=
    na.mono fun _ hx => dB_eq hν hx hb'
  exact ⟨(grad_curvature hν ha' hb').trans_eq h₁.deriv_eq.symm,
    (grad_curvature hν hb' ha').trans_eq h₂.deriv_eq.symm,
    (mixed_curvature hν ha hb).trans_eq h₃.deriv_eq.symm⟩

private lemma axis_neg (hν : gaussianSpectrum V ν) (hb : b ∈ Ioo (0 : ℝ) (1/2)) :
    dB (familyEnergy (pullbackPotential V)) (0,b) < 0 := by
  have hb' := in_unit (Ioo_subset_Icc_self hb)
  have hlt : 2 * b ^ 2 - 1 ≤ -b := by nlinarith [hb.1, hb.2]
  have hm := moment_mono hν 1 hlt (neg_arg hb')
  have hp := moment_pos hν 1 (neg_arg hb')
  rw [dB_eq hν (by norm_num) hb', grad]
  nlinarith [mul_le_mul_of_nonneg_left hm hb.1.le, mul_lt_mul_of_pos_right hb.2 hp]

private lemma energy_swap (f : ℝ → ℝ) (a b : ℝ) :
    familyEnergy f (a,b) = familyEnergy f (b,a) := by
  simp only [familyEnergy, Foundation.depthEnergy, mul_comm b a]
  ring

/-- Symmetry turns an ordered minimum into a minimum on the full closed square. -/
private lemma square_min {f : ℝ → ℝ} {p : Param} (hp : isMinOn f domain p)
    (ha : a ∈ Icc (0 : ℝ) (1/2)) (hb : b ∈ Icc (0 : ℝ) (1/2)) :
    familyEnergy f p ≤ familyEnergy f (a,b) := by
  rcases le_total a b with hab | hba
  · exact hp.2 (a,b) ⟨ha.1, hab, hb.2⟩
  · rw [energy_swap f a b]
    exact hp.2 (b,a) ⟨hb.1, hba, ha.2⟩

/-- At each endpoint, the explicit derivative has the sign opposite to the
one-sided first-order condition. Hence the ordinary derivative vanishes there too. -/
private lemma coordinate_stationary (hν : gaussianSpectrum V ν)
    (ha : a ∈ Icc (0 : ℝ) (1/2)) (hb : b ∈ Icc (0 : ℝ) (1/2))
    (hmin : ∀ x ∈ Icc (0 : ℝ) (1/2), familyEnergy (pullbackPotential V) (a,b) ≤
      familyEnergy (pullbackPotential V) (x,b)) :
    grad ν a b = 0 := by
  obtain ⟨hleft, hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp
    (first_deriv hν (in_unit ha) (in_unit hb))
  apply le_antisymm
  · rcases ha.1.eq_or_lt with he | hpos
    · subst a
      have hp := moment_pos hν 1 (show (0 : ℝ) < 1 by norm_num)
      simp only [grad, neg_zero, zero_mul, mul_zero, add_zero]
      nlinarith [mul_le_mul_of_nonneg_right hb.2 hp.le]
    · apply le_of_tendsto hleft
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds hpos)] with x hxa hx
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hmin x ⟨le_of_lt hx, (le_of_lt hxa).trans ha.2⟩))
        (sub_nonpos.mpr (le_of_lt hxa))
  · rcases ha.2.eq_or_lt with he | hlt
    · subst a
      have hp := moment_pos hν 1 (cross_arg (in_unit ha) (in_unit hb))
      rw [grad, show 2 * (1 / 2 : ℝ) ^ 2 - 1 = -(1 / 2) by norm_num]
      nlinarith [mul_nonneg hb.1 hp.le]
    · apply ge_of_tendsto hright
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds hlt)] with x hax hx
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hmin x ⟨ha.1.trans (le_of_lt hax), le_of_lt hx⟩))
        (sub_nonneg.mpr (le_of_lt hax))

private lemma stationary (hν : gaussianSpectrum V ν)
    (ha : a ∈ Icc (0 : ℝ) (1/2)) (hb : b ∈ Icc (0 : ℝ) (1/2))
    (hp : isMinOn (pullbackPotential V) domain (a,b)) :
    grad ν a b = 0 ∧ grad ν b a = 0 := by
  refine ⟨coordinate_stationary hν ha hb (fun x hx => square_min hp hx hb),
    coordinate_stationary hν hb ha ?_⟩
  intro y hy
  rw [energy_swap _ b a, energy_swap _ y a]
  exact square_min hp ha hy

/-- Keep integrability with the value when combining spectral identities. -/
private def IntegralEq (ν : Measure ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Integrable f ν ∧ (∫ l, f l ∂ν) = x

section

variable {f g : ℝ → ℝ} {x y : ℝ}

private lemma IntegralEq.add (hf : IntegralEq ν f x) (hg : IntegralEq ν g y) :
    IntegralEq ν (fun l => f l + g l) (x + y) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private lemma IntegralEq.sub (hf : IntegralEq ν f x) (hg : IntegralEq ν g y) :
    IntegralEq ν (fun l => f l - g l) (x - y) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

private lemma IntegralEq.scale (hf : IntegralEq ν f x) (c : ℝ) :
    IntegralEq ν (fun l => c * f l) (c * x) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

private lemma IntegralEq.congr (hf : IntegralEq ν f x) (hfg : ∀ l, f l = g l) :
    IntegralEq ν g x := by
  rw [← funext hfg]
  exact hf

end

private lemma gaussian_integral (hν : gaussianSpectrum V ν) (ht : t < 1) :
    IntegralEq ν (fun l => gaussian l t) (pullbackPotential V t) :=
  ⟨by simpa only [pow_zero, one_mul] using hν.2.2.1 t ht 0, (hν.2.2.2 t ht).symm⟩

private lemma weighted_integral (hν : gaussianSpectrum V ν) (ht : t < 1) :
    IntegralEq ν (fun l => l * gaussian l t) (M ν 1 t) := by
  unfold IntegralEq M
  simpa only [pow_one] using And.intro (hν.2.2.1 t ht 1)
    (rfl : (∫ l, l ^ (1 : ℕ) * gaussian l t ∂ν) = _)

private lemma energy_integral (hν : gaussianSpectrum V ν) (ha : |a| < 1) (hb : |b| < 1) :
    IntegralEq ν (fun l => energyAt l (a,b)) (familyEnergy (pullbackPotential V) (a,b)) := by
  have h₁ := (gaussian_integral hν (neg_arg ha)).scale 2
  have h₂ := (gaussian_integral hν (neg_arg hb)).scale 2
  have h₃ := (gaussian_integral hν (cross_arg ha hb)).scale 4
  exact ((((h₁.add h₂).add h₃).add (gaussian_integral hν (pair_arg ha))).add
    (gaussian_integral hν (pair_arg hb)))

private lemma radial_integral (hν : gaussianSpectrum V ν) (ha : |a| < 1) :
    grad ν a a = -2 * (∫ l, l * radial a l ∂ν) := by
  have h₁ := weighted_integral hν (neg_arg ha)
  have h₂ := weighted_integral hν (cross_arg ha ha)
  have h₃ := weighted_integral hν (pair_arg ha)
  have hr := (h₁.sub ((h₂.add h₃).scale (2*a))).congr
    (g := fun l => l * radial a l) (by intro l; simp only [radial, pow_two]; ring)
  rw [hr.2, grad]
  ring

private lemma h_integral (hν : gaussianSpectrum V ν) (ha : |a| < 1) :
    IntegralEq ν (fun l => l * h l a)
      (a * M ν 1 (-a) - 2 * a^2 * M ν 1 (2*a^2-1)) := by
  have h₁ := (weighted_integral hν (neg_arg ha)).scale a
  have h₂ := (weighted_integral hν (pair_arg ha)).scale (2*a^2)
  refine (h₁.sub h₂).congr ?_
  intro l
  unfold h
  ring

/-- In the fixed-product direction the two occurrences of the cross term
cancel. The calculation works at the endpoint as well. -/
private lemma kernel_integral (hν : gaussianSpectrum V ν) (ha : |a| < 1) (hb : |b| < 1)
    (hab : a < b) (hga : grad ν a b = 0) (hgb : grad ν b a = 0) :
    (∫ l, l * kernel l (a,b) ∂ν) = 0 := by
  have hs := (h_integral hν ha).sub (h_integral hν hb)
  simp only [kernel, ite_eq_right hab.ne, ← mul_div_assoc, mul_sub]
  rw [integral_div, hs.2]
  apply div_eq_zero_iff.mpr
  left
  simp only [grad, mul_comm b a] at hga hgb
  linear_combination (-a / 2) * hga + (b / 2) * hgb

private lemma stationary_spectrum : StationarySpectrum := by
  rintro V ν hν ⟨a,b⟩ hp
  obtain ⟨ha, hab, hb⟩ : DepthDomain a b := hp.1
  have ha' : a ∈ Icc (0 : ℝ) (1/2) := ⟨ha, hab.trans hb⟩
  have hb' : b ∈ Icc (0 : ℝ) (1/2) := ⟨ha.trans hab, hb⟩
  obtain ⟨hga, hgb⟩ := stationary hν ha' hb' hp
  have ua := in_unit ha'
  have ub := in_unit hb'
  refine ⟨(dA_eq hν ua ub).trans hga, (dB_eq hν ua ub).trans hgb, ?_,
    fun hlt => kernel_integral hν ua ub hlt hga hgb, ?_⟩
  · have he := energy_integral hν (show |(0 : ℝ)| < 1 by norm_num)
      (show |(1/2 : ℝ)| < 1 by norm_num)
    have ht : endpoint ∈ domain := by norm_num [domain, endpoint, triangle, DepthDomain]
    exact ((energy_integral hν ua ub).sub he).2.trans_le (sub_nonpos.mpr (hp.2 endpoint ht))
  · intro he
    change a = b at he
    subst b
    rw [radial_integral hν ua] at hga
    exact (mul_eq_zero.mp hga).resolve_left (by norm_num)

private lemma axis_and_depth_derivatives : AxisAndDepthDerivatives := by
  intro V ν hν
  refine ⟨?_, fun b hb => axis_neg hν hb, ?_⟩
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha, hab, hb⟩ : DepthDomain a b := hp
    exact derivatives_pos hν ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩
  · intro x hx
    have ux := in_unit hx
    have hd := energy_deriv hν (hasDerivAt_id' x) (hasDerivAt_id' x) ux ux
    exact (hd.congr_deriv (by rw [radial_integral hν ux]; ring)).deriv

end A03

/-- R01–R02. Coordinate stationarity and the first two depth derivatives of
a Gaussian mixture, including the boundary of the ordered depth domain. -/
theorem a03 : a03Spec :=
  ⟨A03.stationary_spectrum, A03.axis_and_depth_derivatives⟩

end

end FivePointMonotone.Solutions.PhaseDiagram.Domain

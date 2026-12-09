import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import FivePointMonotone.Solutions.Foundation.F9
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# PD-A02. The Gaussian spectrum of a completely monotone potential

Taylor expansion at squared distance `2 + 2r` gives a positive measure on the grid
`j / r` whose transform at `t` is the pullback at `r * (exp (t / r) - 1)`.
The approximations have common mass `V 2`. Their moment at `1 / 2` gives
tightness, and clipping the exponential kernels identifies the weak limit.
-/

open FivePointMonotone FivePointMonotone.Foundation FivePointMonotone.Solutions.Foundation
open FivePointMonotone.PhaseDiagram.Domain MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.A02
noncomputable section

variable {V : ℝ → ℝ}

-- The signed derivatives and the change of scale in `from_scale` below are
-- adapted from the private proof in FivePointMonotone/Solutions/Foundation/F10.lean.
private def D (V : ℝ → ℝ) (n : ℕ) (x : ℝ) := (-1 : ℝ)^n * deriv^[n] V x

/-- Expand from an arbitrary positive squared distance towards zero using F9. -/
private lemma from_scale (hv : PositiveHalfline V) {b x : ℝ} (hx : 0 < x) (hxb : x ≤ b) :
    HasSum (fun n : ℕ => D V n b / (n.factorial : ℝ) * (b-x)^n) (V x) := by
  have hb := hx.trans_le hxb
  let u := fun t : ℝ => b - b*t
  have hu : MapsTo u physicalInterval (Ioi 0) := by
    intro t ht
    change 0 < b - b*t
    exact sub_pos.mpr (mul_lt_of_lt_one_right hb ht.2)
  have hi : MapsTo u interiorInterval (Ioi 0) := hu.mono_left Ioo_subset_Ico_self
  have hc : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hf : WeakAnalytic (V ∘ u) := by
    refine ⟨hv.1.continuousOn.comp hc.continuous.continuousOn hu,
      hv.1.comp hc.contDiffOn hi, ?_⟩
    intro n t ht
    change 0 ≤ deriv^[n] (fun z => V (b - b*z)) t
    rw [deriv_affine_pullback isOpen_Ioi hv.1 b n t (hi ht), ← neg_one_mul b,
      mul_comm (-1 : ℝ) b, mul_pow, mul_assoc]
    exact mul_nonneg (pow_nonneg hb.le _) (hv.2.1 n _ (hi ht))
  let t := (b-x)/b
  have he : b*t = b-x := mul_div_cancel₀ _ hb.ne'
  have h := f9.atCenter _ hf 0 t (by norm_num) (div_nonneg (sub_nonneg.mpr hxb) hb.le)
    ((div_lt_one hb).mpr (by linarith))
  rw [show (V ∘ u) t = V x by simp [u, he]] at h
  refine h.congr_fun fun n => ?_
  change _ = deriv^[n] (fun z => V (b - b*z)) 0 / (n.factorial : ℝ) * (t-0)^n
  rw [deriv_affine_pullback isOpen_Ioi hv.1 b n 0 (by simpa using hb),
    mul_zero, sub_zero, sub_zero, ← he, mul_pow, ← neg_one_mul b, mul_pow]
  unfold D
  ring

private def shift (r t : ℝ) := r * (Real.exp (t / r) - 1)

private def coeff (V : ℝ → ℝ) (r : ℝ) (j : ℕ) :=
  D V j (2 + 2 * r) / (j.factorial : ℝ) * (2 * r) ^ j

private lemma coeff_nonneg (hv : PositiveHalfline V) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    0 ≤ coeff V r j :=
  mul_nonneg (div_nonneg (hv.2.1 j _ (by positivity)) (by positivity)) (by positivity)

/-- Exponentiating the Taylor parameter turns the terms into a Laplace sum.
The shift tends to the identity as the scale tends to infinity. -/
private lemma coeff_sum (hv : PositiveHalfline V) {r t : ℝ} (hr : 0 < r)
    (ht : shift r t < 1) :
    HasSum (fun j : ℕ => coeff V r j * gaussian (j / r) t) (pullbackPotential V (shift r t)) := by
  have hx : 0 < 2 - 2 * shift r t := by linarith
  have hid : 2 + 2 * r - (2 - 2 * shift r t) = 2 * r * Real.exp (t / r) := by
    unfold shift
    ring
  have hxb : 2 - 2 * shift r t ≤ 2 + 2 * r := sub_nonneg.mp (hid.symm ▸
    (show 0 ≤ 2 * r * Real.exp (t / r) by positivity))
  refine (from_scale hv hx hxb).congr_fun fun j => ?_
  unfold coeff gaussian
  rw [hid, mul_pow (2 * r) (Real.exp (t / r)),
    show (j : ℝ) / r * t = j * (t / r) by ring, Real.exp_nat_mul, mul_assoc]

private lemma shift_limit (t : ℝ) :
    Tendsto (fun k : ℕ => shift (k + 1) t) atTop (𝓝 t) := by
  have h : HasDerivAt (fun s : ℝ => Real.exp (t * s)) t 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul t).exp
  have hu : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  simpa [Function.comp_def, smul_eq_mul, shift, div_eq_mul_inv] using
    h.tendsto_slope_zero_right.comp hu

private def discrete (V : ℝ → ℝ) (r : ℝ) : Measure ℝ :=
  Measure.sum (fun j : ℕ => ENNReal.ofReal (coeff V r j) • Measure.dirac ((j : ℝ) / r))

private lemma discrete_integral (hv : PositiveHalfline V) {r t : ℝ} (hr : 0 < r)
    (ht : shift r t < 1) :
    Integrable (fun l => gaussian l t) (discrete V r) ∧
    (∫ l, gaussian l t ∂discrete V r) = pullbackPotential V (shift r t) := by
  have h := coeff_sum hv hr ht
  unfold discrete
  constructor
  · apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
    simpa [gaussian, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ENNReal.toReal_ofReal (coeff_nonneg hv hr _)] using h.summable
  · rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
    simpa [smul_eq_mul, ENNReal.toReal_ofReal (coeff_nonneg hv hr _)] using h.tsum_eq

private lemma discrete_mass (hv : PositiveHalfline V) {r : ℝ} (hr : 0 < r) :
    discrete V r univ = ENNReal.ofReal (V 2) := by
  have h : HasSum (coeff V r) (V 2) := by
    simpa [gaussian, shift, pullbackPotential] using
      coeff_sum hv hr (t := 0) (by simp [shift])
  rw [discrete, Measure.sum_apply _ MeasurableSet.univ, ← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (coeff_nonneg hv hr) h.summable]
  simp

private lemma discrete_support {r : ℝ} (hr : 0 < r) : discrete V r (Iio 0) = 0 := by
  rw [discrete, Measure.sum_apply _ measurableSet_Iio]
  refine tsum_eq_zero_iff.mpr fun j => ?_
  have hn : (j : ℝ) / r ∉ Iio 0 := not_lt.mpr (show 0 ≤ (j : ℝ) / r by positivity)
  simp [indicator_of_notMem hn]

private lemma approximating_measures (hv : PositiveHalfline V) :
    ∃ μ : ℕ → Measure ℝ, (∀ k, μ k (Iio 0) = 0) ∧
      (∀ k, μ k univ = ENNReal.ofReal (V 2)) ∧
      (∀ t < 1, (∀ᶠ k in atTop, Integrable (fun l => gaussian l t) (μ k)) ∧
        Tendsto (fun k => ∫ l, gaussian l t ∂μ k) atTop (𝓝 (pullbackPotential V t))) := by
  refine ⟨fun k => discrete V (k + 1), fun k => discrete_support (by positivity),
    fun k => discrete_mass hv (by positivity), ?_⟩
  intro t ht
  have hs := shift_limit t
  have he := hs.eventually (gt_mem_nhds ht)
  have hc : ContinuousAt (pullbackPotential V) t := by
    have hx : 2 - 2 * t ∈ Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith
    exact (hv.1.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hx)).comp
      (f := fun x : ℝ => 2 - 2 * x)
      (show ContinuousAt (fun x : ℝ => 2 - 2 * x) t by fun_prop)
  exact ⟨he.mono fun k hk => (discrete_integral hv (by positivity) hk).1,
    (hc.tendsto.comp hs).congr' (he.mono fun k hk =>
      (discrete_integral hv (by positivity) hk).2.symm)⟩

private lemma ae_nonneg_of_support {ν : Measure ℝ} (hs : ν (Iio 0) = 0) :
    ∀ᵐ x ∂ν, 0 ≤ x := by
  simpa only [ae_iff, not_le, Iio] using hs

/-- One common exponential moment bounds the mass outside a compact interval. -/
private lemma compact_tail {ν : FiniteMeasure ℝ} {C : ℝ} (hc : 0 < C)
    (hs : (ν : Measure ℝ) (Iio 0) = 0)
    (hi : Integrable (fun x => gaussian x (1 / 2)) (ν : Measure ℝ))
    (hb : (∫ x, gaussian x (1 / 2) ∂(ν : Measure ℝ)) ≤ C)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ν (Icc 0 (2 * (C / (ε : ℝ))))ᶜ ≤ ε := by
  let r := C / (ε : ℝ)
  have he : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hr : 0 < r := div_pos hc he
  have hle : (ν : Measure ℝ) (Icc 0 (2 * r))ᶜ ≤
      (ν : Measure ℝ) {x | r ≤ gaussian x (1 / 2)} := by
    apply measure_mono_ae
    filter_upwards [ae_nonneg_of_support hs] with x hx
    intro hxc
    have hxr : 2 * r < x := lt_of_not_ge fun h => hxc ⟨hx, h⟩
    exact le_trans (by linarith : r ≤ x * (1 / 2) + 1) (Real.add_one_le_exp _)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => (Real.exp_pos _).le) hi r
  apply NNReal.coe_le_coe.mp
  apply (mul_le_mul_iff_right₀ hr).mp
  calc
    _ ≤ r * (ν : Measure ℝ).real {x | r ≤ gaussian x (1 / 2)} :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) hle) hr.le
    _ ≤ C := hmark.trans hb
    _ = _ := (div_mul_cancel₀ _ he.ne').symm

/-- Work along a filter finer than the sequence filter, so compactness suffices
without a metrizability assumption on the space of finite measures. -/
private lemma weak_cluster {μ : ℕ → FiniteMeasure ℝ} {m : ℝ≥0} {b : ℝ}
    (hs : ∀ k, (μ k : Measure ℝ) (Iio 0) = 0)
    (hm : ∀ k, (μ k).mass = m)
    (hi : ∀ᶠ k in atTop, Integrable (fun l => gaussian l (1 / 2)) (μ k : Measure ℝ))
    (hb : Tendsto (fun k => ∫ l, gaussian l (1 / 2) ∂(μ k : Measure ℝ)) atTop (𝓝 b)) :
    ∃ (ν : FiniteMeasure ℝ) (L : Ultrafilter ℕ), (L : Filter ℕ) ≤ atTop ∧
      Tendsto μ L (𝓝 ν) ∧ (ν : Measure ℝ) (Iio 0) = 0 := by
  let C := max b 0 + 1
  have hc : 0 < C := by unfold C; linarith [le_max_right b 0]
  have hbc : b < C := by unfold C; linarith [le_max_left b 0]
  obtain ⟨u, -, hu, hu0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  let K := fun n : ℕ => Icc (0 : ℝ) (2 * (C / (u n : ℝ)))
  have hK := isCompact_setOfPred_finiteMeasure_mass_eq_compl_isCompact_le m hu0
    (K := K) (fun n => isCompact_Icc) (Or.inl inferInstance)
  have hev : ∀ᶠ k in atTop, μ k ∈
      {ν : FiniteMeasure ℝ | ν.mass = m ∧ ∀ n, ν (K n)ᶜ ≤ u n} := by
    filter_upwards [hi, hb.eventually_lt_const hbc] with k hk hk'
    exact ⟨hm k, fun n => compact_tail hc (hs k) hk hk'.le (hu n)⟩
  obtain ⟨ν, -, hν⟩ := hK.exists_mapClusterPt_of_frequently hev.frequently
  obtain ⟨L, hL, hw⟩ := mapClusterPt_iff_ultrafilter.mp hν
  refine ⟨ν, L, hL, hw, (ν.null_iff_toMeasure_null _).mp ?_⟩
  exact le_antisymm (FiniteMeasure.apply_le_of_tendsto_of_isOpen hw isOpen_Iio
    (Eventually.of_forall fun k => ((μ k).null_iff_toMeasure_null _ |>.mpr (hs k)).le)) bot_le

private def clipped (t : ℝ) (m : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun l => min (gaussian l t) (Real.exp m))
    (by unfold gaussian; fun_prop) (Real.exp m) fun l => by
      rw [gaussian, Real.norm_eq_abs,
        abs_of_nonneg (le_min (Real.exp_pos _).le (Real.exp_pos _).le)]
      exact min_le_right _ _

private lemma clip_nonneg (t : ℝ) (m : ℕ) (l : ℝ) : 0 ≤ clipped t m l :=
  le_min (Real.exp_pos _).le (Real.exp_pos _).le

private lemma clip_le (t : ℝ) (m : ℕ) (l : ℝ) : clipped t m l ≤ gaussian l t :=
  min_le_left _ _

private lemma clip_eq (t l : ℝ) : ∀ᶠ m : ℕ in atTop, clipped t m l = gaussian l t := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (l * t))] with m hm
  exact min_eq_left (Real.exp_le_exp.mpr hm)

/-- A nearby transform bounds the discarded tail uniformly, for either sign of t. -/
private lemma clip_error (t l : ℝ) (m : ℕ) {d : ℝ} (hd : 0 < d) :
    gaussian l t ≤ clipped t m l + Real.exp (-(d * m)) * gaussian l ((1 + d) * t) := by
  change Real.exp (l * t) ≤ min (Real.exp (l * t)) (Real.exp m) +
    Real.exp (-(d * m)) * Real.exp (l * ((1 + d) * t))
  rw [← Real.exp_add]
  rcases le_total (l * t) (m : ℝ) with h | h
  · rw [min_eq_left (Real.exp_le_exp.mpr h)]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · refine le_add_of_nonneg_of_le (le_min (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left h hd.le]

private lemma clip_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] (t B : ℝ)
    (hb : ∀ m, (∫ l, clipped t m l ∂ν) ≤ B) :
    Integrable (fun l => gaussian l t) ν := by
  have hnn : 0 ≤ᵐ[ν] fun l => gaussian l t := Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hc : Continuous (fun l => gaussian l t) := by unfold gaussian; fun_prop
  refine ⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
  let f (m : ℕ) (l : ℝ) := ENNReal.ofReal (clipped t m l)
  have he (l : ℝ) : ENNReal.ofReal (gaussian l t) = ⨆ m, f m l := by
    obtain ⟨m, hm⟩ := (clip_eq t l).exists
    apply le_antisymm
    · exact le_iSup_of_le m (le_of_eq (congrArg ENNReal.ofReal hm.symm))
    · exact iSup_le fun i => ENNReal.ofReal_le_ofReal (clip_le _ _ _)
  have hmono : Monotone f := by
    intro m n h l
    exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Real.exp_le_exp.mpr (by exact_mod_cast h)))
  have hmeas (m : ℕ) : Measurable (f m) := (clipped t m).continuous.measurable.ennreal_ofReal
  simp_rw [he]
  rw [lintegral_iSup hmeas hmono]
  refine lt_of_le_of_lt (iSup_le fun m => ?_) (ENNReal.ofReal_lt_top (r := B))
  exact (ofReal_integral_eq_lintegral_ofReal ((clipped t m).integrable ν)
    (Eventually.of_forall (clip_nonneg t m))).symm.le.trans (ENNReal.ofReal_le_ofReal (hb m))

/-- Transfer the pointwise transform limits to the weak limit. First pass to
bounded continuous kernels, then remove the truncations using a nearby moment. -/
private lemma laplace_limit {μ : ℕ → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ} {F : ℝ → ℝ}
    {L : Filter ℕ} [L.NeBot] (hw : Tendsto μ L (𝓝 ν))
    (hf : ∀ t < 1, (∀ᶠ k in L, Integrable (fun l => gaussian l t) (μ k : Measure ℝ)) ∧
      Tendsto (fun k => ∫ l, gaussian l t ∂(μ k : Measure ℝ)) L (𝓝 (F t)))
    (t : ℝ) (ht : t < 1) :
    Integrable (fun l => gaussian l t) (ν : Measure ℝ) ∧
      (∫ l, gaussian l t ∂(ν : Measure ℝ)) = F t := by
  obtain ⟨hi, hlim⟩ := hf t ht
  have hclip := fun m => FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hw (clipped t m)
  have hb (m : ℕ) : (∫ l, clipped t m l ∂(ν : Measure ℝ)) ≤ F t := by
    apply le_of_tendsto_of_tendsto (hclip m) hlim
    filter_upwards [hi] with k hk
    exact integral_mono ((clipped t m).integrable _) hk (clip_le t m)
  have hint := clip_integrable (ν : Measure ℝ) t (F t) hb
  refine ⟨hint, ?_⟩
  have he : ∀ᶠ d in 𝓝[>] (0 : ℝ), (1 + d) * t < 1 := by
    have hc : ContinuousWithinAt (fun d : ℝ => (1 + d) * t) (Ioi 0) 0 := by fun_prop
    exact hc.tendsto.eventually (gt_mem_nhds (by simpa using ht))
  obtain ⟨d, hd, hd'⟩ :=
    ((show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from self_mem_nhdsWithin).and he).exists
  obtain ⟨hi', hlim'⟩ := hf _ hd'
  have hlower (m : ℕ) :
      F t ≤ (∫ l, clipped t m l ∂(ν : Measure ℝ)) + Real.exp (-(d * m)) * F ((1 + d) * t) := by
    apply le_of_tendsto_of_tendsto hlim ((hclip m).add (hlim'.const_mul _))
    filter_upwards [hi, hi'] with k hk hk'
    simp only [← integral_const_mul, ← integral_add ((clipped t m).integrable _)
      (hk'.const_mul (Real.exp (-(d * m))))]
    exact integral_mono hk (((clipped t m).integrable _).add (hk'.const_mul _))
      (fun l => clip_error t l m hd)
  have hdlim : Tendsto (fun m : ℕ => Real.exp (-(d * m)) * F ((1 + d) * t)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hd)).mul_const (F ((1 + d) * t))
  have htr : Tendsto (fun m : ℕ => ∫ l, clipped t m l ∂(ν : Measure ℝ)) atTop
      (𝓝 (∫ l, gaussian l t ∂(ν : Measure ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun l => gaussian l t)
      (fun m => (clipped t m).continuous.aestronglyMeasurable) hint
    · exact fun m => Eventually.of_forall fun l => by
        rw [Real.norm_eq_abs, abs_of_nonneg (clip_nonneg _ _ _)]
        exact clip_le _ _ _
    · exact Eventually.of_forall fun l =>
        tendsto_const_nhds.congr' ((clip_eq t l).mono fun _ h => h.symm)
  refine le_antisymm (le_of_tendsto htr (Eventually.of_forall hb)) ?_
  simpa using ge_of_tendsto (htr.add hdlim) (Eventually.of_forall hlower)

/-- The single Taylor term of order n at λ(u-t) absorbs the polynomial factor. -/
private lemma integrable_moment {ν : Measure ℝ} (hs : ν (Iio 0) = 0)
    (hi : ∀ u < 1, Integrable (fun l => gaussian l u) ν)
    (t : ℝ) (ht : t < 1) (n : ℕ) : Integrable (fun l => l ^ n * gaussian l t) ν := by
  obtain ⟨u, htu, hu⟩ := exists_between ht
  have hd := sub_pos.mpr htu
  refine ((hi u hu).const_mul ((n.factorial : ℝ) / (u - t) ^ n)).mono' ?_ ?_
  · unfold gaussian
    exact Continuous.aestronglyMeasurable (by fun_prop)
  filter_upwards [ae_nonneg_of_support hs] with l hl
  have h := Real.pow_div_factorial_le_exp (l * (u - t)) (mul_nonneg hl hd.le) n
  rw [mul_pow, div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))] at h
  have hlp : l ^ n ≤ (n.factorial : ℝ) / (u - t) ^ n * Real.exp (l * (u - t)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hd _), mul_comm (n.factorial : ℝ)]
    exact h
  unfold gaussian
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (n.factorial : ℝ) / (u - t) ^ n * Real.exp (l * (u - t)) * Real.exp (l * t) :=
      mul_le_mul_of_nonneg_right hlp (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show l * (u - t) + l * t = l * u by ring]

/-- If only the zero exponent has mass, the representation is constant on the
whole positive distance half-line. -/
private lemma positive_mass (hv : PositiveHalfline V) {ν : Measure ℝ}
    (hs : ν (Iio 0) = 0)
    (he : ∀ t < 1, (∫ l, gaussian l t ∂ν) = pullbackPotential V t) :
    ν (Ioi 0) ≠ 0 := by
  intro hz
  have hle : ∀ᵐ l ∂ν, l ≤ 0 := by simpa only [ae_iff, not_le, Ioi] using hz
  have hrep (x : ℝ) (hx : 0 < x) : V x = ∫ l, gaussian l (1 - x / 2) ∂ν := by
    simpa only [pullbackPotential, show 2 - 2 * (1 - x / 2) = x by ring] using
      (he (1 - x / 2) (by linarith)).symm
  obtain ⟨x, y, hx, hy, hxy⟩ := hv.2.2
  apply hxy
  rw [hrep x hx, hrep y hy]
  apply integral_congr_ae
  filter_upwards [ae_nonneg_of_support hs, hle] with l hl hl'
  simp [le_antisymm hl' hl, gaussian]

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.A02

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open A02

/-- Bernstein–Widder in Gaussian coordinates on the full half-line t < 1. -/
theorem a02 : a02Spec := by
  intro V hv
  obtain ⟨ρ, hs, hm, hf⟩ := approximating_measures hv
  let μ : ℕ → FiniteMeasure ℝ := fun k =>
    ⟨ρ k, ⟨by rw [hm k]; exact ENNReal.ofReal_lt_top⟩⟩
  have hmass (k : ℕ) : (μ k).mass = (ENNReal.ofReal (V 2)).toNNReal :=
    congrArg ENNReal.toNNReal (hm k)
  obtain ⟨hi, hb⟩ := hf (1 / 2) (by norm_num)
  obtain ⟨ν, L, hL, hw, hν⟩ := weak_cluster (μ := μ) hs hmass hi hb
  have hrep := laplace_limit (F := pullbackPotential V) hw (fun t ht =>
    ⟨(hf t ht).1.filter_mono hL, (hf t ht).2.mono_left hL⟩)
  have he := fun t ht => (hrep t ht).2
  exact ⟨ν, hν, positive_mass hv hν he,
    integrable_moment hν (fun t ht => (hrep t ht).1), fun t ht => (he t ht).symm⟩

end FivePointMonotone.Solutions.PhaseDiagram.Domain

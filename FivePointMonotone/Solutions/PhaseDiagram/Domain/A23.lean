import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import FivePointMonotone.Solutions.Foundation.F10

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone
open FivePointMonotone.PhaseDiagram
open FivePointMonotone.PhaseDiagram.Domain
open Filter MeasureTheory Set
open scoped Topology ENNReal ContDiff

private theorem continuous_energyAt (v : ℝ) : Continuous (energyAt v) := by
  unfold energyAt familyEnergy Foundation.depthEnergy gaussian
  fun_prop

private theorem continuous_diagonalGap (v b : ℝ) : Continuous (diagonalGap v b) := by
  unfold diagonalGap
  exact (continuous_energyAt v).sub continuous_const

private theorem isClosed_domain : IsClosed domain := by
  have h1 : IsClosed {p : Param | (0 : ℝ) ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : Param | p.1 ≤ p.2} := isClosed_le continuous_fst continuous_snd
  have h3 : IsClosed {p : Param | p.2 ≤ (1 / 2 : ℝ)} := isClosed_le continuous_snd continuous_const
  have heq : domain = {p : Param | (0 : ℝ) ≤ p.1} ∩ ({p : Param | p.1 ≤ p.2} ∩ {p : Param | p.2 ≤ (1 / 2 : ℝ)}) := by
    ext p
    rfl
  rw [heq]
  exact h1.inter (h2.inter h3)

private theorem volume_domain_lt_top : volume domain < ⊤ := by
  have hsub : domain ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro p ⟨hp1, hp12, hp2⟩
    exact ⟨⟨hp1, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem hasDerivAt_diag_gaussian (v x : ℝ) :
    HasDerivAt (fun s => energyAt v (square s)) (-4 * v * radial x v) x := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (v * (-s))) (-v * Real.exp (v * (-x))) x := by
    have ha : HasDerivAt (fun s : ℝ => v * (-s)) (v * (-1)) x :=
      (hasDerivAt_id' x).neg.const_mul v
    refine ha.exp.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (v * (s * s))) ((2 * v * x) * Real.exp (v * (x * x))) x := by
    have hm : HasDerivAt (fun s : ℝ => s * s) (1 * x + x * 1) x :=
      (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    have ha : HasDerivAt (fun s : ℝ => v * (s * s)) (v * (1 * x + x * 1)) x :=
      hm.const_mul v
    refine ha.exp.congr_deriv ?_
    ring
  have h3 : HasDerivAt (fun s : ℝ => Real.exp (v * (2 * s ^ 2 - 1)))
      ((4 * v * x) * Real.exp (v * (2 * x ^ 2 - 1))) x := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x :=
      hasDerivAt_pow 2 x
    have ha := ((hsq.const_mul (2 : ℝ)).sub_const (1 : ℝ)).const_mul v
    refine ha.exp.congr_deriv ?_
    ring
  have hsum : HasDerivAt (fun s => energyAt v (square s))
      (2 * (-v * Real.exp (v * (-x))) + 2 * (-v * Real.exp (v * (-x))) +
        4 * ((2 * v * x) * Real.exp (v * (x * x))) +
        (4 * v * x) * Real.exp (v * (2 * x ^ 2 - 1)) +
        (4 * v * x) * Real.exp (v * (2 * x ^ 2 - 1))) x := by
    unfold energyAt familyEnergy Foundation.depthEnergy square gaussian
    exact ((((h1.const_mul 2).add (h1.const_mul 2)).add (h2.const_mul 4)).add h3).add h3
  refine hsum.congr_deriv ?_
  unfold radial gaussian
  rw [show x * x = x ^ 2 by ring]
  ring

private theorem strictMonoOn_neg_radial {v : ℝ} (hv : 0 < v) :
    StrictMonoOn (fun s => -4 * v * radial s v) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hexp1 : Real.exp (v * (-y)) < Real.exp (v * (-x)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hxy_sq : x ^ 2 ≤ y ^ 2 := by nlinarith
  have hexp2 : Real.exp (v * x ^ 2) ≤ Real.exp (v * y ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp3 : Real.exp (v * (2 * x ^ 2 - 1)) ≤ Real.exp (v * (2 * y ^ 2 - 1)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hsum_le : x * (Real.exp (v * x ^ 2) + Real.exp (v * (2 * x ^ 2 - 1))) ≤
      y * (Real.exp (v * y ^ 2) + Real.exp (v * (2 * y ^ 2 - 1))) := by
    refine mul_le_mul (le_of_lt hxy) (add_le_add hexp2 hexp3) ?_ hy
    positivity
  unfold radial gaussian
  nlinarith

private theorem diag_gaussian_gt_of_lt_pos_radial {s v x : ℝ}
    (hs : 0 ≤ s) (hv : 0 < v) (hrad_pos : 0 < radial s v)
    (hx0 : 0 ≤ x) (hxs : x < s) :
    energyAt v (square s) < energyAt v (square x) := by
  have hmono := strictMonoOn_neg_radial hv
  have hs_neg : -4 * v * radial s v < 0 := by nlinarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun u => energyAt v (square u)) (fun u => -4 * v * radial u v) hxs
    (fun u _ => (hasDerivAt_diag_gaussian v u).continuousAt.continuousWithinAt)
    (fun u _ => hasDerivAt_diag_gaussian v u)
  have hξ_neg : -4 * v * radial ξ v < 0 :=
    lt_trans (hmono (le_trans hx0 (le_of_lt hξ.1)) hs hξ.2) hs_neg
  have hpos : 0 < s - x := sub_pos.mpr hxs
  rw [eq_div_iff (ne_of_gt hpos)] at hslope
  nlinarith

private theorem iter_deriv_distanceGaussian (v : ℝ) (n : ℕ) :
    (deriv^[n]) (distanceGaussian v) = fun r => (-v / 2) ^ n * distanceGaussian v r := by
  induction n with
  | zero =>
    ext r
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext r
    have hlin := ((hasDerivAt_id' r).div_const (2 : ℝ)).const_sub (1 : ℝ)
    have ha : HasDerivAt (fun u : ℝ => v * (1 - u / 2)) (-v / 2) r := by
      refine (hlin.const_mul v).congr_deriv ?_
      ring
    have hexp : HasDerivAt (fun u : ℝ => (-v / 2) ^ n * distanceGaussian v u)
        ((-v / 2) ^ (n + 1) * distanceGaussian v r) r := by
      unfold distanceGaussian gaussian
      refine (ha.exp.const_mul ((-v / 2) ^ n)).congr_deriv ?_
      ring
    exact hexp.deriv

private theorem positiveHalfline_distanceGaussian {v : ℝ} (hv : 0 < v) :
    Foundation.PositiveHalfline (distanceGaussian v) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold distanceGaussian gaussian
    fun_prop
  · intro n r _
    rw [iter_deriv_distanceGaussian v n]
    have hpow : (-1 : ℝ) ^ n * ((-v / 2) ^ n * distanceGaussian v r) =
        (v / 2) ^ n * distanceGaussian v r := by
      rw [← mul_assoc, ← mul_pow]
      ring_nf
    rw [hpow]
    unfold distanceGaussian gaussian
    positivity
  · refine ⟨1, 2, by norm_num, by norm_num, ?_⟩
    unfold distanceGaussian gaussian
    exact ne_of_gt (Real.exp_lt_exp.mpr (by linarith))

private theorem pullback_distanceGaussian (v : ℝ) :
    pullbackPotential (distanceGaussian v) = gaussian v := by
  ext t
  unfold pullbackPotential distanceGaussian gaussian
  ring_nf

private theorem hasDerivAt_pullback {V : ℝ → ℝ} (hV : Foundation.PositiveHalfline V)
    {t : ℝ} (ht : t < 1) :
    ∃ c > 0, HasDerivAt (pullbackPotential V) c t := by
  have hs_pos : 0 < 2 - 2 * t := by linarith
  have hdiff : DifferentiableAt ℝ V (2 - 2 * t) :=
    (hV.1.contDiffAt (isOpen_Ioi.mem_nhds hs_pos)).differentiableAt (by simp)
  have hstrict := FivePointMonotone.Solutions.Foundation.f10.strictDerivatives V hV 1 (2 - 2 * t)
    zero_lt_one hs_pos
  simp only [pow_one, Function.iterate_one] at hstrict
  refine ⟨-2 * deriv V (2 - 2 * t), by linarith, ?_⟩
  have hlin : HasDerivAt (fun u : ℝ => 2 - 2 * u) (-2 : ℝ) t := by
    refine (((hasDerivAt_id' t).const_mul (2 : ℝ)).const_sub (2 : ℝ)).congr_deriv ?_
    ring
  unfold pullbackPotential
  exact (HasDerivAt.comp t hdiff.hasDerivAt hlin).congr_deriv (by ring)

private theorem not_minOn_zero_of_prefix_squares
    {V : ℝ → ℝ} (hV : Foundation.PositiveHalfline V)
    {s : ℝ} (hs_pos : 0 < s)
    {Ω : Set Param} (h_sq_sub : ∀ x ∈ Icc (0 : ℝ) s, square x ∈ Ω) :
    ¬ isMinOn (pullbackPotential V) Ω (square 0) := by
  intro hmin
  let g : ℝ → ℝ := fun u => familyEnergy (pullbackPotential V) (square u)
  obtain ⟨c₁, hc₁, hd1⟩ := hasDerivAt_pullback hV (show -(0 : ℝ) < 1 by norm_num)
  obtain ⟨c₂, _, hd2⟩ := hasDerivAt_pullback hV (show (0 : ℝ) * 0 < 1 by norm_num)
  obtain ⟨c₃, _, hd3⟩ := hasDerivAt_pullback hV (show 2 * (0 : ℝ) ^ 2 - 1 < 1 by norm_num)
  have hu1 : HasDerivAt (fun u : ℝ => -u) (-1 : ℝ) 0 := (hasDerivAt_id' (0 : ℝ)).neg
  have hu2 : HasDerivAt (fun u : ℝ => u * u) (0 : ℝ) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))).congr_deriv (by ring)
  have hu3 : HasDerivAt (fun u : ℝ => 2 * u ^ 2 - 1) (0 : ℝ) 0 :=
    (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 : ℝ)).sub_const (1 : ℝ)).congr_deriv (by ring)
  have h1 : HasDerivAt (pullbackPotential V ∘ fun u : ℝ => -u) (c₁ * (-1)) 0 :=
    HasDerivAt.comp (0 : ℝ) hd1 hu1
  have h2 : HasDerivAt (pullbackPotential V ∘ fun u : ℝ => u * u) (c₂ * 0) 0 :=
    HasDerivAt.comp (0 : ℝ) hd2 hu2
  have h3 : HasDerivAt (pullbackPotential V ∘ fun u : ℝ => 2 * u ^ 2 - 1) (c₃ * 0) 0 :=
    HasDerivAt.comp (0 : ℝ) hd3 hu3
  have hg : HasDerivAt g (-4 * c₁) 0 := by
    unfold g familyEnergy Foundation.depthEnergy square
    exact (((((h1.const_mul 2).add (h1.const_mul 2)).add (h2.const_mul 4)).add h3).add h3).congr_deriv
      (by ring)
  have hd_neg : -4 * c₁ < 0 := by linarith
  have hev := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (gt_mem_nhds hd_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  let x := min (s / 2) (ε / 2)
  have hx_pos : 0 < x := lt_min (by linarith) (by linarith)
  have hx_le : x ≤ s := le_trans (min_le_left _ _) (by linarith)
  have hx_dist : dist x 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hslope_lt : slope g 0 x < 0 := hball hx_dist (ne_of_gt hx_pos)
  rw [slope_def_field, sub_zero, div_lt_iff₀ hx_pos] at hslope_lt
  have hge : g 0 ≤ g x := hmin.2 (square x) (h_sq_sub x ⟨le_of_lt hx_pos, hx_le⟩)
  linarith

private theorem volume_thinStrip_le {s d : ℝ} (_hs : s < 1 / 2) (hd : 0 < d) :
    volume (thinStrip s d) ≤ ENNReal.ofReal (d * (1 / 2 - s)) := by
  let S : Set Param := {p : Param | s < p.2 ∧ p.2 ≤ 1 / 2 ∧ p.2 - d < p.1 ∧ p.1 ≤ p.2}
  have hsub : thinStrip s d ⊆ S := by
    rintro p ⟨⟨_, hp12, hp2⟩, hsum, hdiff⟩
    exact ⟨by linarith, hp2, by linarith, hp12⟩
  have hS_meas : MeasurableSet S := by
    have m1 : MeasurableSet {p : Param | s < p.2} := (isOpen_lt continuous_const continuous_snd).measurableSet
    have m2 : MeasurableSet {p : Param | p.2 ≤ (1 / 2 : ℝ)} := (isClosed_le continuous_snd continuous_const).measurableSet
    have m3 : MeasurableSet {p : Param | p.2 - d < p.1} :=
      (isOpen_lt (continuous_snd.sub continuous_const) continuous_fst).measurableSet
    have m4 : MeasurableSet {p : Param | p.1 ≤ p.2} := (isClosed_le continuous_fst continuous_snd).measurableSet
    have heq : S = {p : Param | s < p.2} ∩ ({p : Param | p.2 ≤ (1 / 2 : ℝ)} ∩
        ({p : Param | p.2 - d < p.1} ∩ {p : Param | p.1 ≤ p.2})) := by
      ext p
      rfl
    rw [heq]
    exact m1.inter (m2.inter (m3.inter m4))
  refine le_trans (measure_mono hsub) ?_
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS_meas]
  have hslice : (fun y : ℝ => volume ((fun x : ℝ => (x, y)) ⁻¹' S)) =
      (Ioc s (1 / 2)).indicator (fun _ => ENNReal.ofReal d) := by
    ext y
    by_cases hy : y ∈ Ioc s (1 / 2)
    · rw [indicator_of_mem hy]
      have hpre : (fun x : ℝ => (x, y)) ⁻¹' S = Ioc (y - d) y := by
        ext x
        exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨hy.1, hy.2, h.1, h.2⟩⟩
      rw [hpre, Real.volume_Ioc]
      ring_nf
    · rw [indicator_of_notMem hy]
      have hpre : (fun x : ℝ => (x, y)) ⁻¹' S = ∅ := by
        ext x
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro h
        exact hy ⟨h.1, h.2.1⟩
      rw [hpre, measure_empty]
  rw [hslice, lintegral_indicator measurableSet_Ioc, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Ioc, ← ENNReal.ofReal_mul (le_of_lt hd)]

theorem a23 : a23Spec := by
  intro h_strict h_int_del h_nec s l t m A L lT b v K
    h_exact h_stab h_K h_Kb h_Krad h_nat h_gphase
  have h_sq : squareCritical s l := h_exact.2.2.1
  have h_diag : diagonalCritical t m := h_exact.2.2.2.1
  have ht_lt_s : t < s := by
    rcases h_diag.1 with ⟨_, ht_hi⟩
    rcases h_sq.1 with ⟨hs_lo, _⟩
    linarith
  have hs_pos : 0 < s := by
    rcases h_sq.1 with ⟨hs_lo, _⟩
    linarith
  have hs_lt_b : s < b := by
    rcases h_sq.1 with ⟨_, hs_hi⟩
    rcases h_stab.1 with ⟨hb_lo, _⟩
    linarith
  have hb_lt_half : b < 1 / 2 := by
    rcases h_stab.1 with ⟨_, hb_hi⟩
    linarith
  have hs_lt_half : s < 1 / 2 := lt_trans hs_lt_b hb_lt_half
  have hl_pos : 0 < l := by
    rcases h_sq.2.1 with ⟨hl_lo, _⟩
    linarith
  have hs_Kdom : s ∈ Ioc 0 (158 / 1000) := by
    rcases h_sq.1 with ⟨hs_lo, hs_hi⟩
    exact ⟨by linarith, by linarith⟩
  have hKs_pos : 0 < K s := (h_K.2 s hs_Kdom).1
  have hrad_Ks_pos : 0 < radial s (K s) := h_Krad s ⟨hs_pos, hs_lt_b⟩
  let H := softDeletion K s
  have hH_sub_dom : H ⊆ domain := fun p hp => hp.1
  have hH_lt_top : volume H < ⊤ := lt_of_le_of_lt (measure_mono hH_sub_dom) volume_domain_lt_top
  have hH_ne_top : volume H ≠ ⊤ := ne_of_lt hH_lt_top
  have h_nec_s : ∀ Ω, retainedClass Ω s → H ⊆ domain \ Ω :=
    (h_nec s l b v K h_sq h_stab h_K h_Kb h_Krad h_gphase).2
  -- Prove the d > 0 family properties first (Conjunct 3)
  have h_family : ∀ d > 0,
      let Ω := domain \ (H ∪ thinStrip s d)
      retainedClass Ω s ∧ restrictedRealizable Ω ∩ Set.range square = square '' Ioc 0 s ∧
      volume H ≤ volume (domain \ Ω) ∧
      volume (domain \ Ω) ≤ volume H + ENNReal.ofReal (d * (1 / 2 - s)) := by
    intro d hd
    let U₁ : Set Param := {p : Param | z p < s ^ 2} ∩ {p : Param | diagonalGap (K s) s p < 0}
    let U₂ : Set Param := {p : Param | 2 * s < p.1 + p.2} ∩ {p : Param | p.2 - p.1 < d}
    have hU₁_open : IsOpen U₁ :=
      (isOpen_lt (continuous_fst.mul continuous_snd) continuous_const).inter
        (isOpen_lt (continuous_diagonalGap (K s) s) continuous_const)
    have hU₂_open : IsOpen U₂ :=
      (isOpen_lt continuous_const (continuous_fst.add continuous_snd)).inter
        (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const)
    let Ω := domain \ (H ∪ thinStrip s d)
    have hΩ_closed : IsClosed Ω := by
      have heq : Ω = domain ∩ (U₁ ∪ U₂)ᶜ := by
        ext p
        change (p ∈ domain ∧ ¬ (p ∈ H ∨ p ∈ thinStrip s d)) ↔ (p ∈ domain ∧ ¬ (p ∈ U₁ ∨ p ∈ U₂))
        simp only [H, softDeletion, thinStrip, domain, U₁, U₂]
        change (triangle p ∧ ¬ ((triangle p ∧ z p < s ^ 2 ∧ diagonalGap (K s) s p < 0) ∨
            (triangle p ∧ 2 * s < p.1 + p.2 ∧ p.2 - p.1 < d))) ↔
          (triangle p ∧ ¬ ((z p < s ^ 2 ∧ diagonalGap (K s) s p < 0) ∨
            (2 * s < p.1 + p.2 ∧ p.2 - p.1 < d)))
        tauto
      rw [heq]
      exact isClosed_domain.inter (hU₁_open.union hU₂_open).isClosed_compl
    have h_prefix_sq : ∀ x ∈ Icc (0 : ℝ) s, square x ∈ Ω := by
      rintro x ⟨hx0, hxs⟩
      refine ⟨⟨hx0, le_rfl, le_trans hxs (le_of_lt hs_lt_half)⟩, ?_⟩
      rintro (⟨_, hzx, hgap⟩ | ⟨_, hsum, _⟩)
      · rcases lt_or_eq_of_le hxs with hlt | rfl
        · have hgt := diag_gaussian_gt_of_lt_pos_radial (le_of_lt hs_pos) hKs_pos hrad_Ks_pos hx0 hlt
          unfold diagonalGap at hgap
          linarith
        · unfold z square at hzx
          nlinarith
      · unfold square at hsum
        linarith
    have h_rel_int : ∀ x ∈ Ioo 0 s, relativeInterior Ω (square x) := by
      rintro x ⟨hx_pos, hxs⟩
      let W : Set Param := {p : Param | 0 < diagonalGap (K s) s p} ∩ {p : Param | p.1 + p.2 < 2 * s}
      have hW_open : IsOpen W :=
        (isOpen_lt continuous_const (continuous_diagonalGap (K s) s)).inter
          (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)
      refine ⟨W, hW_open, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · change 0 < energyAt (K s) (square x) - energyAt (K s) (square s)
          linarith [diag_gaussian_gt_of_lt_pos_radial (le_of_lt hs_pos) hKs_pos hrad_Ks_pos (le_of_lt hx_pos) hxs]
        · change x + x < 2 * s
          linarith
      · rintro p ⟨hp_dom, hp_gap, hp_sum⟩
        refine ⟨hp_dom, ?_⟩
        rintro (⟨_, _, hneg⟩ | ⟨_, hgt, _⟩)
        · change 0 < diagonalGap (K s) s p at hp_gap
          linarith
        · change p.1 + p.2 < 2 * s at hp_sum
          linarith
    have h_int_real : constrainedInteriorRealizations Ω s := by
      refine h_int_del s l t m A L lT b v K h_exact h_stab h_K h_Kb h_Krad s
        ⟨ht_lt_s, le_of_lt hs_lt_b⟩ Ω hΩ_closed ?_ h_rel_int
      rintro p ⟨hp_dom, hp_not⟩
      exact ⟨hp_dom, fun hpH => hp_not (Or.inl hpH)⟩
    have hs_real : square s ∈ restrictedRealizable Ω := by
      have hs_min_dom : isMinOn (gaussian l) domain (square s) :=
        (h_gphase.2.1 (square s)).mpr (Or.inr rfl)
      refine ⟨distanceGaussian l, positiveHalfline_distanceGaussian hl_pos, ?_⟩
      rw [pullback_distanceGaussian]
      exact ⟨h_prefix_sq s ⟨le_of_lt hs_pos, le_rfl⟩, fun q hq => hs_min_dom.2 q hq.1⟩
    have hs_cl : square s ∈ offDiagonalClosure Ω := by
      have h_cl_closed : IsClosed (offDiagonalClosure Ω) := isClosed_closure
      have h_mem_cl : square s ∈ closure (offDiagonalClosure Ω) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ := min (s / 2) (ε / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hδ_le_s : δ ≤ s / 2 := min_le_left _ _
        have hδ_le_ε : δ ≤ ε / 2 := min_le_right _ _
        refine ⟨square (s - δ), (h_int_real (s - δ) ⟨by linarith, by linarith⟩).2, ?_⟩
        change dist (s, s) (s - δ, s - δ) < ε
        rw [Prod.dist_eq, Real.dist_eq]
        have hsub : s - (s - δ) = δ := by ring
        rw [hsub, abs_of_pos hδ_pos, max_self]
        linarith
      rwa [h_cl_closed.closure_eq] at h_mem_cl
    have h_sq_real_eq : restrictedRealizable Ω ∩ Set.range square = square '' Ioc 0 s := by
      ext p
      constructor
      · rintro ⟨⟨V, hV, hp_min⟩, ⟨x, rfl⟩⟩
        have hx_Ω : square x ∈ Ω := hp_min.1
        have hx0 : 0 ≤ x := hx_Ω.1.1
        have hx_half : x ≤ 1 / 2 := hx_Ω.1.2.2
        have hx_le_s : x ≤ s := by
          by_contra h_gt
          have hsx : s < x := lt_of_not_ge h_gt
          have hx_strip : square x ∈ thinStrip s d :=
            ⟨⟨hx0, le_rfl, hx_half⟩, by change 2 * s < x + x; linarith, by change x - x < d; linarith⟩
          exact hx_Ω.2 (Or.inr hx_strip)
        have hx_ne0 : x ≠ 0 := by
          intro h0
          subst h0
          exact not_minOn_zero_of_prefix_squares hV hs_pos h_prefix_sq hp_min
        exact ⟨x, ⟨lt_of_le_of_ne hx0 (Ne.symm hx_ne0), hx_le_s⟩, rfl⟩
      · rintro ⟨x, ⟨hx_pos, hxs⟩, rfl⟩
        refine ⟨?_, ⟨x, rfl⟩⟩
        rcases lt_or_eq_of_le hxs with hlt | rfl
        · exact (h_int_real x ⟨hx_pos, hlt⟩).1
        · exact hs_real
    have h_retained : retainedClass Ω s := by
      refine ⟨hΩ_closed, Set.sdiff_subset, ?_, ?_⟩
      · rintro p ⟨x, hx, rfl⟩
        exact h_prefix_sq x hx
      · intro p hp
        rw [h_sq_real_eq] at hp
        rcases hp with ⟨x, ⟨hx_pos, hxs⟩, rfl⟩
        rcases lt_or_eq_of_le hxs with hlt | rfl
        · exact (h_int_real x ⟨hx_pos, hlt⟩).2
        · exact hs_cl
    have h_diff_eq : domain \ Ω = H ∪ thinStrip s d := by
      have h_sub : H ∪ thinStrip s d ⊆ domain :=
        union_subset hH_sub_dom (fun p hp => hp.1)
      exact Set.sdiff_sdiff_cancel_left h_sub
    refine ⟨h_retained, h_sq_real_eq, ?_, ?_⟩
    · rw [h_diff_eq]
      exact measure_mono subset_union_left
    · rw [h_diff_eq]
      exact le_trans (measure_union_le H (thinStrip s d))
        (add_le_add_right (volume_thinStrip_le hs_lt_half hd) (volume H))
  refine ⟨?_, ?_, h_family⟩
  · -- Conjunct 1: strict volume inequality for every retained Ω at s
    intro Ω hΩ
    have h_sub_H : H ⊆ domain \ Ω := h_nec_s Ω hΩ
    refine ⟨h_sub_H, ?_⟩
    have h_le_vol : volume H ≤ volume (domain \ Ω) := measure_mono h_sub_H
    refine lt_of_le_of_ne h_le_vol ?_
    intro h_vol_eq
    have h_diff_lt_top : volume (domain \ Ω) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) volume_domain_lt_top
    have h_all_b : ∀ x ∈ Ioc s b, square x ∈ Ω := by
      rintro x ⟨hsx, hxb⟩
      by_contra hx_not_Ω
      have hx_lt_half : x < 1 / 2 := lt_of_le_of_lt hxb hb_lt_half
      let W : Set Param := {p : Param | s ^ 2 < z p} ∩ Ωᶜ
      have hW_open : IsOpen W :=
        (isOpen_lt continuous_const (continuous_fst.mul continuous_snd)).inter hΩ.1.isOpen_compl
      have hx_W : square x ∈ W := by
        refine ⟨?_, hx_not_Ω⟩
        change s ^ 2 < x * x
        nlinarith
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open (square x) hx_W
      let δ := min (ε / 2) (min (x / 2) ((1 / 2 - x) / 2))
      have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      have hδ_ε : δ ≤ ε / 2 := min_le_left _ _
      have hδ_x : δ ≤ x / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ_half : δ ≤ (1 / 2 - x) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      let R : Set Param := Icc (x - δ) x ×ˢ Icc x (x + δ)
      have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
      have hR_sub : R ⊆ domain \ Ω ∧ Disjoint H R := by
        have hR_in : ∀ p ∈ R, p ∈ domain ∧ p ∈ W := by
          rintro p ⟨⟨hp1_lo, hp1_hi⟩, ⟨hp2_lo, hp2_hi⟩⟩
          refine ⟨⟨by linarith, by linarith, by linarith⟩, hball ?_⟩
          rw [Metric.mem_ball]
          change dist p (x, x) < ε
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          have hd1 : |p.1 - x| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
          have hd2 : |p.2 - x| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
          exact lt_of_le_of_lt (max_le hd1 hd2) (by linarith)
        refine ⟨fun p hp => ⟨(hR_in p hp).1, (hR_in p hp).2.2⟩, Set.disjoint_left.mpr ?_⟩
        intro p hpH hpR
        have hz_lt : z p < s ^ 2 := hpH.2.1
        have hz_gt : s ^ 2 < z p := (hR_in p hpR).2.1
        linarith
      have h_union_sub : H ∪ R ⊆ domain \ Ω := union_subset h_sub_H hR_sub.1
      have h_sum_le : volume H + volume R ≤ volume (domain \ Ω) := by
        rw [← measure_union hR_sub.2 hR_meas]
        exact measure_mono h_union_sub
      have hR_vol : volume R = ENNReal.ofReal δ * ENNReal.ofReal δ := by
        dsimp only [R]
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        have h1 : x - (x - δ) = δ := by ring
        have h2 : x + δ - x = δ := by ring
        rw [h1, h2]
      have hR_pos : 0 < volume R := by
        rw [hR_vol]
        exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr hδ_pos))
          (ne_of_gt (ENNReal.ofReal_pos.mpr hδ_pos))
      rw [← h_vol_eq] at h_sum_le
      have hR_ne_top : volume R ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono (le_trans subset_union_right h_union_sub)) h_diff_lt_top)
      have h_tr_le := ENNReal.toReal_mono hH_ne_top h_sum_le
      rw [ENNReal.toReal_add hH_ne_top hR_ne_top] at h_tr_le
      have hR_tr_pos : 0 < (volume R).toReal := ENNReal.toReal_pos (ne_of_gt hR_pos) hR_ne_top
      linarith
    have hΩ_b : retainedClass Ω b := by
      refine ⟨hΩ.1, hΩ.2.1, ?_, hΩ.2.2.2⟩
      rintro p ⟨x, ⟨hx0, hxb⟩, rfl⟩
      by_cases hxs : x ≤ s
      · exact hΩ.2.2.1 ⟨x, ⟨hx0, hxs⟩, rfl⟩
      · exact h_all_b x ⟨lt_of_not_ge hxs, hxb⟩
    have h_stab_sub : stableDeletion b v ⊆ domain \ Ω := h_nat.2.2.2.2.1 Ω hΩ_b
    have h_soft_b_sub : softDeletion K b ⊆ stableDeletion b v := by
      rintro p ⟨hp1, _, hp3⟩
      exact ⟨hp1, by simpa [h_Kb] using hp3⟩
    have h_strict_vol : volume H < volume (softDeletion K b) :=
      (h_strict t m b v K h_diag h_stab h_K s b (le_of_lt ht_lt_s) hs_lt_b le_rfl).2
    have h_lt_dom : volume H < volume (domain \ Ω) :=
      lt_of_lt_of_le h_strict_vol (measure_mono (Subset.trans h_soft_b_sub h_stab_sub))
    exact ne_of_lt h_lt_dom h_vol_eq
  · -- Conjunct 2: sInf equals volume H
    let M : Set ℝ≥0∞ := {a : ℝ≥0∞ | ∃ Ω, retainedClass Ω s ∧ a = volume (domain \ Ω)}
    refine le_antisymm ?_ ?_
    · by_contra h_not
      have h_lt : volume H < sInf M := lt_of_not_ge h_not
      have h1 := h_family 1 zero_lt_one
      let Ω₁ := domain \ (H ∪ thinStrip s 1)
      have hM1 : volume (domain \ Ω₁) ∈ M := ⟨Ω₁, h1.1, rfl⟩
      have hsInf_lt_top : sInf M < ⊤ :=
        lt_of_le_of_lt (sInf_le hM1)
          (lt_of_le_of_lt (measure_mono Set.sdiff_subset) volume_domain_lt_top)
      have hsInf_ne_top : sInf M ≠ ⊤ := ne_of_lt hsInf_lt_top
      have h_tr_lt : (volume H).toReal < (sInf M).toReal :=
        (ENNReal.toReal_lt_toReal hH_ne_top hsInf_ne_top).mpr h_lt
      let gap := (sInf M).toReal - (volume H).toReal
      have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
      let d := (gap / 2) / (1 / 2 - s)
      have hd_pos : 0 < d := div_pos (by linarith) (by linarith)
      have hd_prod : d * (1 / 2 - s) = gap / 2 :=
        div_mul_cancel₀ (gap / 2) (by linarith)
      have hd_fam := h_family d hd_pos
      let Ωd := domain \ (H ∪ thinStrip s d)
      have hMd : volume (domain \ Ωd) ∈ M := ⟨Ωd, hd_fam.1, rfl⟩
      have h_chain : sInf M ≤ volume H + ENNReal.ofReal (gap / 2) := by
        rw [← hd_prod]
        exact le_trans (sInf_le hMd) hd_fam.2.2.2
      have h_rhs_ne_top : volume H + ENNReal.ofReal (gap / 2) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hH_ne_top, ENNReal.ofReal_ne_top⟩
      have h_tr_le := ENNReal.toReal_mono h_rhs_ne_top h_chain
      rw [ENNReal.toReal_add hH_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by linarith)] at h_tr_le
      dsimp only [gap] at h_tr_le
      linarith
    · refine le_sInf ?_
      rintro a ⟨Ω, hΩ, rfl⟩
      exact measure_mono (h_nec_s Ω hΩ)

end FivePointMonotone.Solutions.PhaseDiagram.Domain

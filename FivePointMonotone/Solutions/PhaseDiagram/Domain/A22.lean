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

private theorem hasDerivAt_diag_gaussian (v x : ℝ) :
    HasDerivAt (fun s => energyAt v (square s)) (-4 * v * radial x v) x := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (v * (-s))) (-v * Real.exp (v * (-x))) x := by
    have ha : HasDerivAt (fun s : ℝ => v * (-s)) (v * (-1)) x :=
      (hasDerivAt_id x).neg.const_mul v
    refine ha.exp.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (v * (s * s))) ((2 * v * x) * Real.exp (v * (x * x))) x := by
    have hm : HasDerivAt (fun s : ℝ => s * s) (1 * x + x * 1) x :=
      (hasDerivAt_id x).mul (hasDerivAt_id x)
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

private theorem diag_gaussian_gt_of_ne {b v x : ℝ}
    (hb : 0 ≤ b) (hv : 0 < v) (hrad : radial b v = 0)
    (hx : 0 ≤ x) (hne : x ≠ b) :
    energyAt v (square b) < energyAt v (square x) := by
  have hmono := strictMonoOn_neg_radial hv
  have hzero : -4 * v * radial b v = 0 := by rw [hrad, mul_zero]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun s => energyAt v (square s)) (fun s => -4 * v * radial s v) hlt
      (fun s _ => (hasDerivAt_diag_gaussian v s).continuousAt.continuousWithinAt)
      (fun s _ => hasDerivAt_diag_gaussian v s)
    have hξ_neg : -4 * v * radial ξ v < 0 := by
      rw [← hzero]
      exact hmono (le_trans hx (le_of_lt hξ.1)) hb hξ.2
    have hpos : 0 < b - x := sub_pos.mpr hlt
    rw [eq_div_iff (ne_of_gt hpos)] at hslope
    nlinarith
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun s => energyAt v (square s)) (fun s => -4 * v * radial s v) hgt
      (fun s _ => (hasDerivAt_diag_gaussian v s).continuousAt.continuousWithinAt)
      (fun s _ => hasDerivAt_diag_gaussian v s)
    have hξ_pos : 0 < -4 * v * radial ξ v := by
      rw [← hzero]
      exact hmono hb (le_trans hb (le_of_lt hξ.1)) hξ.1
    have hpos : 0 < x - b := sub_pos.mpr hgt
    rw [eq_div_iff (ne_of_gt hpos)] at hslope
    nlinarith

private theorem diag_gaussian_le {b v x : ℝ}
    (hb : 0 ≤ b) (hv : 0 < v) (hrad : radial b v = 0) (hx : 0 ≤ x) :
    energyAt v (square b) ≤ energyAt v (square x) := by
  by_cases h : x = b
  · rw [h]
  · exact le_of_lt (diag_gaussian_gt_of_ne hb hv hrad hx h)

private theorem iter_deriv_distanceGaussian (v : ℝ) (n : ℕ) :
    (deriv^[n]) (distanceGaussian v) = fun r => (-v / 2) ^ n * distanceGaussian v r := by
  induction n with
  | zero =>
    ext r
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext r
    have hlin := ((hasDerivAt_id r).div_const (2 : ℝ)).const_sub (1 : ℝ)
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
    refine (((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (2 : ℝ)).congr_deriv ?_
    ring
  unfold pullbackPotential
  exact (HasDerivAt.comp t hdiff.hasDerivAt hlin).congr_deriv (by ring)

private theorem hasDerivAt_diag_pullback {V : ℝ → ℝ} (hV : Foundation.PositiveHalfline V)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      HasDerivAt (fun s : ℝ => familyEnergy (pullbackPotential V) (square s))
        (-4 * c₁ + 8 * x * c₂ + 8 * x * c₃) x := by
  obtain ⟨c₁, hc₁, hd1⟩ := hasDerivAt_pullback hV (show -x < 1 by linarith)
  obtain ⟨c₂, hc₂, hd2⟩ := hasDerivAt_pullback hV (show x * x < 1 by nlinarith)
  obtain ⟨c₃, hc₃, hd3⟩ := hasDerivAt_pullback hV (show 2 * x ^ 2 - 1 < 1 by nlinarith)
  have hu1 : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) x := (hasDerivAt_id' x).neg
  have hu2 : HasDerivAt (fun s : ℝ => s * s) (2 * x) x :=
    ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).congr_deriv (by ring)
  have hu3 : HasDerivAt (fun s : ℝ => 2 * s ^ 2 - 1) (4 * x) x :=
    (((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).sub_const (1 : ℝ)).congr_deriv (by ring)
  have h1 : HasDerivAt (pullbackPotential V ∘ fun s : ℝ => -s) (c₁ * (-1)) x :=
    HasDerivAt.comp x hd1 hu1
  have h2 : HasDerivAt (pullbackPotential V ∘ fun s : ℝ => s * s) (c₂ * (2 * x)) x :=
    HasDerivAt.comp x hd2 hu2
  have h3 : HasDerivAt (pullbackPotential V ∘ fun s : ℝ => 2 * s ^ 2 - 1) (c₃ * (4 * x)) x :=
    HasDerivAt.comp x hd3 hu3
  refine ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, ?_⟩
  unfold familyEnergy Foundation.depthEnergy square
  exact (((((h1.const_mul 2).add (h1.const_mul 2)).add (h2.const_mul 4)).add h3).add h3).congr_deriv
    (by ring)

private theorem not_minOn_zero_of_all_squares
    {V : ℝ → ℝ} (hV : Foundation.PositiveHalfline V)
    {Ω : Set Param} (h_sq_sub : ∀ x ∈ Icc (0 : ℝ) (1 / 2), square x ∈ Ω) :
    ¬ isMinOn (pullbackPotential V) Ω (square 0) := by
  intro hmin
  let g : ℝ → ℝ := fun s => familyEnergy (pullbackPotential V) (square s)
  obtain ⟨c₁, c₂, c₃, hc₁, _, _, hg⟩ :=
    hasDerivAt_diag_pullback hV (le_rfl : (0 : ℝ) ≤ 0) (by norm_num)
  have hd_neg : -4 * c₁ + 8 * (0 : ℝ) * c₂ + 8 * (0 : ℝ) * c₃ < 0 := by linarith
  have hev := (hasDerivAt_iff_tendsto_slope.mp hg).eventually (gt_mem_nhds hd_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  let x := min (1 / 4 : ℝ) (ε / 2)
  have hx_pos : 0 < x := lt_min (by norm_num) (by linarith)
  have hx_le : x ≤ 1 / 2 := le_trans (min_le_left _ _) (by norm_num)
  have hx_dist : dist x 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hslope_lt : slope g 0 x < 0 := hball hx_dist (ne_of_gt hx_pos)
  rw [slope_def_field, sub_zero, div_lt_iff₀ hx_pos] at hslope_lt
  have hge : g 0 ≤ g x := hmin.2 (square x) (h_sq_sub x ⟨le_of_lt hx_pos, hx_le⟩)
  linarith

private theorem not_minOn_half_of_all_squares
    {V : ℝ → ℝ} (hV : Foundation.PositiveHalfline V)
    {Ω : Set Param} (h_sq_sub : ∀ x ∈ Icc (0 : ℝ) (1 / 2), square x ∈ Ω) :
    ¬ isMinOn (pullbackPotential V) Ω (square (1 / 2)) := by
  intro hmin
  let g : ℝ → ℝ := fun s => familyEnergy (pullbackPotential V) (square s)
  have heq_arg : 2 * (1 / 2 : ℝ) ^ 2 - 1 = -(1 / 2 : ℝ) := by norm_num
  have hg' : ∃ d > 0, HasDerivAt g d (1 / 2) := by
    obtain ⟨d₁, _, h_nh⟩ := hasDerivAt_pullback hV (show (- (1 / 2 : ℝ)) < 1 by norm_num)
    obtain ⟨d₂, hd₂, h_q⟩ := hasDerivAt_pullback hV (show ((1 / 2 : ℝ) * (1 / 2)) < 1 by norm_num)
    have hu1 : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) (1 / 2) := (hasDerivAt_id' (1 / 2 : ℝ)).neg
    have hu2 : HasDerivAt (fun s : ℝ => s * s) (1 : ℝ) (1 / 2) :=
      ((hasDerivAt_id' (1 / 2 : ℝ)).mul (hasDerivAt_id' (1 / 2 : ℝ))).congr_deriv (by norm_num)
    have hu3 : HasDerivAt (fun s : ℝ => 2 * s ^ 2 - 1) (2 : ℝ) (1 / 2) :=
      (((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul (2 : ℝ)).sub_const (1 : ℝ)).congr_deriv (by norm_num)
    have h_nh3 : HasDerivAt (pullbackPotential V) d₁ (2 * (1 / 2 : ℝ) ^ 2 - 1) := by
      rwa [heq_arg]
    have h1 : HasDerivAt (pullbackPotential V ∘ fun s : ℝ => -s) (d₁ * (-1)) (1 / 2) :=
      HasDerivAt.comp (1 / 2 : ℝ) h_nh hu1
    have h2 : HasDerivAt (pullbackPotential V ∘ fun s : ℝ => s * s) (d₂ * 1) (1 / 2) :=
      HasDerivAt.comp (1 / 2 : ℝ) h_q hu2
    have h3 : HasDerivAt (pullbackPotential V ∘ fun s : ℝ => 2 * s ^ 2 - 1) (d₁ * 2) (1 / 2) :=
      HasDerivAt.comp (1 / 2 : ℝ) h_nh3 hu3
    refine ⟨4 * d₂, by linarith, ?_⟩
    unfold g familyEnergy Foundation.depthEnergy square
    exact (((((h1.const_mul 2).add (h1.const_mul 2)).add (h2.const_mul 4)).add h3).add h3).congr_deriv
      (by ring)
  obtain ⟨d, hd_pos, hgd⟩ := hg'
  have hev := (hasDerivAt_iff_tendsto_slope.mp hgd).eventually (lt_mem_nhds hd_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  let δ := min (1 / 4 : ℝ) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hx_nonneg : 0 ≤ (1 / 2 : ℝ) - δ := by
    have : δ ≤ 1 / 4 := min_le_left _ _
    linarith
  have hx_lt : (1 / 2 : ℝ) - δ < 1 / 2 := by linarith
  have hx_dist : dist ((1 / 2 : ℝ) - δ) (1 / 2) < ε := by
    rw [Real.dist_eq]
    have hsub : ((1 / 2 : ℝ) - δ) - 1 / 2 = -δ := by ring
    rw [hsub, abs_neg, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hslope_gt : 0 < slope g (1 / 2) ((1 / 2 : ℝ) - δ) := hball hx_dist (ne_of_lt hx_lt)
  rw [slope_def_field] at hslope_gt
  have hneg : ((1 / 2 : ℝ) - δ) - 1 / 2 < 0 := by linarith
  have hnum_neg : g ((1 / 2 : ℝ) - δ) - g (1 / 2) < 0 := by
    by_contra h_not
    have hnum_nonneg : 0 ≤ g ((1 / 2 : ℝ) - δ) - g (1 / 2) := not_lt.mp h_not
    have : (g ((1 / 2 : ℝ) - δ) - g (1 / 2)) / (((1 / 2 : ℝ) - δ) - 1 / 2) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hnum_nonneg (le_of_lt hneg)
    linarith
  have hge : g (1 / 2) ≤ g ((1 / 2 : ℝ) - δ) :=
    hmin.2 (square ((1 / 2 : ℝ) - δ)) (h_sq_sub ((1 / 2 : ℝ) - δ) ⟨hx_nonneg, le_of_lt hx_lt⟩)
  linarith

theorem a22 : a22Spec := by
  intro h_loc h_gshape _h_axis h_int_del h_nec s l t m A L lT b v K
    h_exact h_stab h_supp h_K h_Kb h_Krad h_gphase
  have h_sq : squareCritical s l := h_exact.2.2.1
  have h_diag : diagonalCritical t m := h_exact.2.2.2.1
  have ht_lt_b : t < b := by
    rcases h_diag.1 with ⟨_, ht_hi⟩
    rcases h_stab.1 with ⟨hb_lo, _⟩
    linarith
  have hb_pos : 0 < b := by
    rcases h_stab.1 with ⟨hb_lo, _⟩
    linarith
  have hb_lt_half : b < 1 / 2 := by
    rcases h_stab.1 with ⟨_, hb_hi⟩
    linarith
  have hv_pos : 0 < v := by
    rcases h_stab.2.1 with ⟨hv_lo, _⟩
    linarith
  have h_rad_bv : radial b v = 0 := h_stab.2.2.1
  have h_k_vb : k v b = 0 := h_stab.2.2.2
  let H := stableDeletion b v
  let Ω := domain \ H
  have hΩ_closed : IsClosed Ω := by
    have heq : Ω = domain ∩ {p : Param | 0 ≤ diagonalGap v b p} := by
      ext p
      constructor
      · rintro ⟨hp, hnot⟩
        exact ⟨hp, not_lt.mp fun hlt => hnot ⟨hp, hlt⟩⟩
      · rintro ⟨hp, hge⟩
        exact ⟨hp, fun ⟨_, hlt⟩ => not_lt_of_ge hge hlt⟩
    rw [heq]
    exact isClosed_domain.inter (isClosed_le continuous_const (continuous_diagonalGap v b))
  have h_diag_sub : Set.range square ∩ domain ⊆ Ω := by
    rintro p ⟨⟨x, rfl⟩, hp_dom⟩
    have hx_nonneg : 0 ≤ x := hp_dom.1
    refine ⟨hp_dom, ?_⟩
    rintro ⟨_, hgap_lt⟩
    have hle := diag_gaussian_le (le_of_lt hb_pos) hv_pos h_rad_bv hx_nonneg
    unfold diagonalGap at hgap_lt
    linarith
  have h_all_sq : ∀ x ∈ Icc (0 : ℝ) (1 / 2), square x ∈ Ω := by
    rintro x ⟨hx0, hx1⟩
    exact h_diag_sub ⟨⟨x, rfl⟩, ⟨hx0, le_rfl, hx1⟩⟩
  have h_rel_int : ∀ x ≥ 0, x ≠ b → relativeInterior Ω (square x) := by
    intro x hx0 hne
    refine ⟨{p : Param | 0 < diagonalGap v b p}, isOpen_lt continuous_const (continuous_diagonalGap v b), ?_, ?_⟩
    · change 0 < energyAt v (square x) - energyAt v (square b)
      linarith [diag_gaussian_gt_of_ne (le_of_lt hb_pos) hv_pos h_rad_bv hx0 hne]
    · rintro p ⟨hp_dom, hp_pos⟩
      refine ⟨hp_dom, ?_⟩
      rintro ⟨_, hp_neg⟩
      change diagonalGap v b p > 0 at hp_pos
      linarith
  have hH_prod : ∀ p ∈ H, z p < b ^ 2 := by
    rintro p ⟨hp_tri, hp_gap⟩
    by_contra h_not
    have h_ge : b ^ 2 ≤ z p := not_lt.mp h_not
    have hz_le : z p ≤ 1 / 4 := by
      rcases hp_tri with ⟨hp1, hp12, hp2⟩
      unfold z
      nlinarith
    obtain ⟨c, _, _, _, _, hc_uniq, _, h_fib_ge, _⟩ := h_gshape v hv_pos
    have hbc : b = c := (hc_uniq b ⟨hb_pos, hb_lt_half⟩).mp h_k_vb
    rw [← hbc] at h_fib_ge
    let r := Real.sqrt (z p)
    have hmin_r : isMinOn (gaussian v) (fiber (z p)) (square r) :=
      (h_fib_ge (z p) ⟨h_ge, hz_le⟩ (square r)).mpr rfl
    have hp_fib : p ∈ fiber (z p) := ⟨hp_tri, rfl⟩
    have h_r_le_p : energyAt v (square r) ≤ energyAt v p := hmin_r.2 p hp_fib
    have h_b_le_r : energyAt v (square b) ≤ energyAt v (square r) :=
      diag_gaussian_le (le_of_lt hb_pos) hv_pos h_rad_bv (Real.sqrt_nonneg _)
    unfold diagonalGap at hp_gap
    linarith
  have hH_eq_soft : H = softDeletion K b := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.1, hH_prod p hp, by simpa [h_Kb] using hp.2⟩
    · rintro ⟨hp1, _, hp3⟩
      exact ⟨hp1, by simpa [h_Kb] using hp3⟩
  have h_int_real : constrainedInteriorRealizations Ω b := by
    refine h_int_del s l t m A L lT b v K h_exact h_stab h_K h_Kb h_Krad b ⟨ht_lt_b, le_rfl⟩ Ω hΩ_closed ?_ ?_
    · rw [← hH_eq_soft]
    · intro x hx
      exact h_rel_int x (le_of_lt hx.1) (ne_of_lt hx.2)
  have h_b_real : square b ∈ restrictedRealizable Ω := by
    refine ⟨distanceGaussian v, positiveHalfline_distanceGaussian hv_pos, ?_⟩
    rw [pullback_distanceGaussian]
    refine ⟨h_all_sq b ⟨le_of_lt hb_pos, le_of_lt hb_lt_half⟩, ?_⟩
    rintro p ⟨hp_dom, hp_notH⟩
    have hge : 0 ≤ diagonalGap v b p := not_lt.mp fun hlt => hp_notH ⟨hp_dom, hlt⟩
    unfold diagonalGap energyAt at hge
    linarith
  have h_b_cl : square b ∈ offDiagonalClosure Ω := by
    have h_cl_closed : IsClosed (offDiagonalClosure Ω) := isClosed_closure
    have h_mem_cl : square b ∈ closure (offDiagonalClosure Ω) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (b / 2) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_le_b : δ ≤ b / 2 := min_le_left _ _
      have hδ_le_ε : δ ≤ ε / 2 := min_le_right _ _
      refine ⟨square (b - δ), (h_int_real (b - δ) ⟨by linarith, by linarith⟩).2, ?_⟩
      change dist (b, b) (b - δ, b - δ) < ε
      rw [Prod.dist_eq, Real.dist_eq]
      have hsub : b - (b - δ) = δ := by ring
      rw [hsub, abs_of_pos hδ_pos, max_self]
      linarith
    rwa [h_cl_closed.closure_eq] at h_mem_cl
  have h_sq_real_eq : restrictedRealizable Ω ∩ Set.range square = square '' Ioc 0 b := by
    ext p
    constructor
    · rintro ⟨⟨V, hV, hp_min⟩, ⟨x, rfl⟩⟩
      have hx_dom : triangle (square x) := hp_min.1.1
      have hx0 : 0 ≤ x := hx_dom.1
      have hx_half : x ≤ 1 / 2 := hx_dom.2.2
      have hx_ne0 : x ≠ 0 := by
        intro h0
        subst h0
        exact not_minOn_zero_of_all_squares hV h_all_sq hp_min
      have hx_ne_half : x ≠ 1 / 2 := by
        intro hhalf
        subst hhalf
        exact not_minOn_half_of_all_squares hV h_all_sq hp_min
      have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_ne0)
      have hx_lt_half : x < 1 / 2 := lt_of_le_of_ne hx_half hx_ne_half
      have hx_le_b : x ≤ b := by
        by_contra h_gt
        have hbx : b < x := lt_of_not_ge h_gt
        have hrel := h_rel_int x (le_of_lt hx_pos) (ne_of_gt hbx)
        have hle := (h_loc b v h_stab h_supp V hV Ω Set.sdiff_subset x ⟨hx_pos, hx_lt_half⟩ hrel hp_min).1
        linarith
      exact ⟨x, ⟨hx_pos, hx_le_b⟩, rfl⟩
    · rintro ⟨x, ⟨hx_pos, hx_le_b⟩, rfl⟩
      refine ⟨?_, ⟨x, rfl⟩⟩
      rcases lt_or_eq_of_le hx_le_b with hlt | rfl
      · exact (h_int_real x ⟨hx_pos, hlt⟩).1
      · exact h_b_real
  have h_retained : retainedClass Ω b := by
    refine ⟨hΩ_closed, Set.sdiff_subset, ?_, ?_⟩
    · rintro p ⟨x, ⟨hx0, hxb⟩, rfl⟩
      exact h_all_sq x ⟨hx0, le_trans hxb (le_of_lt hb_lt_half)⟩
    · intro p hp
      rw [h_sq_real_eq] at hp
      rcases hp with ⟨x, ⟨hx_pos, hx_le_b⟩, rfl⟩
      rcases lt_or_eq_of_le hx_le_b with hlt | rfl
      · exact (h_int_real x ⟨hx_pos, hlt⟩).2
      · exact h_b_cl
  have h_nec_b : ∀ Θ, retainedClass Θ b → H ⊆ domain \ Θ :=
    (h_nec s l b v K h_sq h_stab h_K h_Kb h_Krad h_gphase).1
  refine ⟨h_retained, h_diag_sub, hH_prod, h_sq_real_eq, h_nec_b, ?_⟩
  refine ⟨⟨Ω, h_retained, ?_⟩, ?_⟩
  · have hH_sub_dom : H ⊆ domain := fun p hp => hp.1
    rw [Set.sdiff_sdiff_cancel_left hH_sub_dom]
  · rintro a ⟨Θ, hΘ, rfl⟩
    exact measure_mono (h_nec_b Θ hΘ)

end FivePointMonotone.Solutions.PhaseDiagram.Domain

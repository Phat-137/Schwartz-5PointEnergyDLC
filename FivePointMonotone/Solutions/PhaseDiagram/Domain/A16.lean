import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import FivePointMonotone.Solutions.Foundation.F10
import Mathlib.Topology.Order.IntermediateValue

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone
open FivePointMonotone.PhaseDiagram
open FivePointMonotone.PhaseDiagram.Domain
open Filter MeasureTheory Set
open scoped Topology ENNReal

private theorem continuous_energyAt (v : ℝ) : Continuous (energyAt v) := by
  unfold energyAt familyEnergy Foundation.depthEnergy gaussian
  fun_prop

private theorem continuous_diagonalGap (v b : ℝ) : Continuous (diagonalGap v b) := by
  unfold diagonalGap
  exact (continuous_energyAt v).sub continuous_const

private theorem volume_domain_lt_top : volume domain < ⊤ := by
  have hsub : domain ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro p ⟨hp1, hp12, hp2⟩
    exact ⟨⟨hp1, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem differentiableAt_diagonalGap_profile
    {L : ℝ → ℝ} {s : ℝ} (hL : DifferentiableAt ℝ L s) (p : Param) :
    DifferentiableAt ℝ (fun u => diagonalGap (L u) u p) s := by
  unfold diagonalGap energyAt familyEnergy Foundation.depthEnergy square gaussian
  have hid : DifferentiableAt ℝ (fun u : ℝ => u) s := differentiableAt_id
  have hc : ∀ c : ℝ, DifferentiableAt ℝ (fun _ : ℝ => c) s := fun c => differentiableAt_const c
  have he1 : DifferentiableAt ℝ (fun u => Real.exp (L u * -p.1)) s :=
    (hL.mul (hc (-p.1))).exp
  have he2 : DifferentiableAt ℝ (fun u => Real.exp (L u * -p.2)) s :=
    (hL.mul (hc (-p.2))).exp
  have he3 : DifferentiableAt ℝ (fun u => Real.exp (L u * (p.1 * p.2))) s :=
    (hL.mul (hc (p.1 * p.2))).exp
  have he4 : DifferentiableAt ℝ (fun u => Real.exp (L u * (2 * p.1 ^ 2 - 1))) s :=
    (hL.mul (hc (2 * p.1 ^ 2 - 1))).exp
  have he5 : DifferentiableAt ℝ (fun u => Real.exp (L u * (2 * p.2 ^ 2 - 1))) s :=
    (hL.mul (hc (2 * p.2 ^ 2 - 1))).exp
  have hs1 : DifferentiableAt ℝ (fun u => Real.exp (L u * -u)) s :=
    (hL.mul hid.neg).exp
  have hs2 : DifferentiableAt ℝ (fun u => Real.exp (L u * (u * u))) s :=
    (hL.mul (hid.mul hid)).exp
  have hs3 : DifferentiableAt ℝ (fun u => Real.exp (L u * (2 * u ^ 2 - 1))) s :=
    (hL.mul (((hid.pow 2).const_mul 2).sub (hc 1))).exp
  have hE1 := ((((he1.const_mul 2).add (he2.const_mul 2)).add (he3.const_mul 4)).add he4).add he5
  have hE2 := ((((hs1.const_mul 2).add (hs1.const_mul 2)).add (hs2.const_mul 4)).add hs3).add hs3
  exact hE1.sub hE2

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

private theorem diag_gaussian_gt_of_lt_nonneg_radial {s v x : ℝ}
    (hs : 0 ≤ s) (hv : 0 < v) (hrad : 0 ≤ radial s v)
    (hx0 : 0 ≤ x) (hxs : x < s) :
    energyAt v (square s) < energyAt v (square x) := by
  have hmono := strictMonoOn_neg_radial hv
  have hs_nonpos : -4 * v * radial s v ≤ 0 := by nlinarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun u => energyAt v (square u)) (fun u => -4 * v * radial u v) hxs
    (fun u _ => (hasDerivAt_diag_gaussian v u).continuousAt.continuousWithinAt)
    (fun u _ => hasDerivAt_diag_gaussian v u)
  have hξ_neg : -4 * v * radial ξ v < 0 :=
    lt_of_lt_of_le (hmono (le_trans hx0 (le_of_lt hξ.1)) hs hξ.2) hs_nonpos
  have hpos : 0 < s - x := sub_pos.mpr hxs
  rw [eq_div_iff (ne_of_gt hpos)] at hslope
  nlinarith

private theorem hasDerivAt_first_coord (v b u : ℝ) :
    HasDerivAt (fun a => energyAt v (a, b))
      (-2 * v * Real.exp (v * (-u)) + 4 * v * b * Real.exp (v * (u * b)) +
        4 * v * u * Real.exp (v * (2 * u ^ 2 - 1))) u := by
  have h1 : HasDerivAt (fun a : ℝ => Real.exp (v * (-a))) (-v * Real.exp (v * (-u))) u := by
    have ha : HasDerivAt (fun a : ℝ => v * (-a)) (v * (-1)) u :=
      (hasDerivAt_id' u).neg.const_mul v
    refine ha.exp.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun _ : ℝ => Real.exp (v * (-b))) 0 u := hasDerivAt_const u _
  have h3 : HasDerivAt (fun a : ℝ => Real.exp (v * (a * b)))
      ((v * b) * Real.exp (v * (u * b))) u := by
    have ha : HasDerivAt (fun a : ℝ => v * (a * b)) (v * (1 * b)) u :=
      ((hasDerivAt_id' u).mul_const b).const_mul v
    refine ha.exp.congr_deriv ?_
    ring
  have h4 : HasDerivAt (fun a : ℝ => Real.exp (v * (2 * a ^ 2 - 1)))
      ((4 * v * u) * Real.exp (v * (2 * u ^ 2 - 1))) u := by
    have hsq : HasDerivAt (fun a : ℝ => a ^ 2) ((2 : ℕ) * u ^ (2 - 1)) u :=
      hasDerivAt_pow 2 u
    have ha := ((hsq.const_mul (2 : ℝ)).sub_const (1 : ℝ)).const_mul v
    refine ha.exp.congr_deriv ?_
    ring
  have h5 : HasDerivAt (fun _ : ℝ => Real.exp (v * (2 * b ^ 2 - 1))) 0 u := hasDerivAt_const u _
  unfold energyAt familyEnergy Foundation.depthEnergy gaussian
  exact (((((h1.const_mul 2).add (h2.const_mul 2)).add (h3.const_mul 4)).add h4).add h5).congr_deriv
    (by ring)

private theorem diagonalGap_pos_of_le_s {s v : ℝ} (hs : 0 ≤ s) (hv : 0 < v)
    (hrad : 0 ≤ radial s v) {p : Param} (hp : triangle p) (hz : z p < s ^ 2) (hp2 : p.2 ≤ s) :
    0 < diagonalGap v s p := by
  rcases hp with ⟨hp1_nonneg, hp12, _⟩
  have hp1_lt_s : p.1 < s := by
    by_contra h_ge
    have : s ≤ p.1 := not_lt.mp h_ge
    unfold z at hz
    nlinarith
  have h_sq_le : energyAt v (square s) ≤ energyAt v (square p.2) := by
    rcases lt_or_eq_of_le hp2 with hlt | rfl
    · exact le_of_lt (diag_gaussian_gt_of_lt_nonneg_radial hs hv hrad (le_trans hp1_nonneg hp12) hlt)
    · exact le_rfl
  rcases lt_or_eq_of_le hp12 with h12_lt | h12_eq
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun a => energyAt v (a, p.2))
      (fun u => -2 * v * Real.exp (v * (-u)) + 4 * v * p.2 * Real.exp (v * (u * p.2)) +
        4 * v * u * Real.exp (v * (2 * u ^ 2 - 1)))
      h12_lt
      (fun u _ => (hasDerivAt_first_coord v p.2 u).continuousAt.continuousWithinAt)
      (fun u _ => hasDerivAt_first_coord v p.2 u)
    have hξ0 : 0 ≤ ξ := le_trans hp1_nonneg (le_of_lt hξ.1)
    have hξ_lt_s : ξ < s := lt_of_lt_of_le hξ.2 hp2
    have hexp1 : Real.exp (v * (-s)) < Real.exp (v * (-ξ)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hξp2 : ξ * p.2 ≤ s ^ 2 := by nlinarith
    have hexp2 : Real.exp (v * (ξ * p.2)) ≤ Real.exp (v * s ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξp2 (le_of_lt hv))
    have hξ_sq : ξ ^ 2 ≤ s ^ 2 := by nlinarith
    have hexp3 : Real.exp (v * (2 * ξ ^ 2 - 1)) ≤ Real.exp (v * (2 * s ^ 2 - 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hv))
    have hterm2 : p.2 * Real.exp (v * (ξ * p.2)) ≤ s * Real.exp (v * s ^ 2) :=
      mul_le_mul hp2 hexp2 (by positivity) hs
    have hterm3 : ξ * Real.exp (v * (2 * ξ ^ 2 - 1)) ≤ s * Real.exp (v * (2 * s ^ 2 - 1)) :=
      mul_le_mul (le_of_lt hξ_lt_s) hexp3 (by positivity) hs
    have hd_lt_rad : -2 * v * Real.exp (v * (-ξ)) + 4 * v * p.2 * Real.exp (v * (ξ * p.2)) +
        4 * v * ξ * Real.exp (v * (2 * ξ ^ 2 - 1)) < -2 * v * radial s v := by
      unfold radial gaussian
      nlinarith
    have hd_neg : -2 * v * Real.exp (v * (-ξ)) + 4 * v * p.2 * Real.exp (v * (ξ * p.2)) +
        4 * v * ξ * Real.exp (v * (2 * ξ ^ 2 - 1)) < 0 :=
      lt_of_lt_of_le hd_lt_rad (by nlinarith)
    have hpos : 0 < p.2 - p.1 := sub_pos.mpr h12_lt
    rw [eq_div_iff (ne_of_gt hpos)] at hslope
    have h_ab_gt : energyAt v (square p.2) < energyAt v p := by
      change energyAt v (p.2, p.2) < energyAt v (p.1, p.2)
      nlinarith
    unfold diagonalGap
    linarith
  · have hp2_lt_s : p.2 < s := by rwa [← h12_eq]
    have h_strict := diag_gaussian_gt_of_lt_nonneg_radial hs hv hrad (le_trans hp1_nonneg hp12) hp2_lt_s
    have hp_eq : p = square p.2 := by
      ext
      · exact h12_eq
      · rfl
    rw [hp_eq]
    unfold diagonalGap
    linarith

private theorem hasDerivAt_axis_gaussian (v b : ℝ) :
    HasDerivAt (fun u => energyAt v (0, u))
      (-2 * v * Real.exp (v * (-b)) + 4 * v * b * Real.exp (v * (2 * b ^ 2 - 1))) b := by
  have h1 : HasDerivAt (fun _ : ℝ => Real.exp (v * (-(0 : ℝ)))) 0 b := hasDerivAt_const b _
  have h2 : HasDerivAt (fun u : ℝ => Real.exp (v * (-u))) (-v * Real.exp (v * (-b))) b := by
    have ha : HasDerivAt (fun u : ℝ => v * (-u)) (v * (-1)) b :=
      (hasDerivAt_id' b).neg.const_mul v
    refine ha.exp.congr_deriv ?_
    ring
  have h3 : HasDerivAt (fun u : ℝ => Real.exp (v * ((0 : ℝ) * u))) 0 b := by
    simpa [zero_mul] using (hasDerivAt_const b (Real.exp 0))
  have h4 : HasDerivAt (fun _ : ℝ => Real.exp (v * (2 * (0 : ℝ) ^ 2 - 1))) 0 b := hasDerivAt_const b _
  have h5 : HasDerivAt (fun u : ℝ => Real.exp (v * (2 * u ^ 2 - 1)))
      ((4 * v * b) * Real.exp (v * (2 * b ^ 2 - 1))) b := by
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) ((2 : ℕ) * b ^ (2 - 1)) b :=
      hasDerivAt_pow 2 b
    have ha := ((hsq.const_mul (2 : ℝ)).sub_const (1 : ℝ)).const_mul v
    refine ha.exp.congr_deriv ?_
    ring
  unfold energyAt familyEnergy Foundation.depthEnergy gaussian
  exact (((((h1.const_mul 2).add (h2.const_mul 2)).add (h3.const_mul 4)).add h4).add h5).congr_deriv
    (by ring)

private theorem strictAntiOn_axis_diagonalGap {v s : ℝ} (hv : 0 < v) :
    StrictAntiOn (fun b => diagonalGap v s (0, b)) (Icc 0 (1 / 2)) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun u => energyAt v (0, u))
    (fun u => -2 * v * Real.exp (v * (-u)) + 4 * v * u * Real.exp (v * (2 * u ^ 2 - 1)))
    hlt
    (fun u _ => (hasDerivAt_axis_gaussian v u).continuousAt.continuousWithinAt)
    (fun u _ => hasDerivAt_axis_gaussian v u)
  have hξ_pos : 0 < ξ := lt_of_le_of_lt hb₁.1 hξ.1
  have hξ_lt : ξ < 1 / 2 := lt_of_lt_of_le hξ.2 hb₂.2
  have hexp_lt : Real.exp (v * (2 * ξ ^ 2 - 1)) < Real.exp (v * (-ξ)) := by
    refine Real.exp_lt_exp.mpr ?_
    have hquad : 2 * ξ ^ 2 - 1 < -ξ := by nlinarith
    nlinarith
  have hd_neg : -2 * v * Real.exp (v * (-ξ)) + 4 * v * ξ * Real.exp (v * (2 * ξ ^ 2 - 1)) < 0 := by
    have h1 : 4 * v * ξ * Real.exp (v * (2 * ξ ^ 2 - 1)) < 4 * v * ξ * Real.exp (v * (-ξ)) :=
      mul_lt_mul_of_pos_left hexp_lt (by positivity)
    have h2 : 4 * v * ξ * Real.exp (v * (-ξ)) < 2 * v * Real.exp (v * (-ξ)) :=
      mul_lt_mul_of_pos_right (by nlinarith) (Real.exp_pos _)
    linarith
  have hpos : 0 < b₂ - b₁ := sub_pos.mpr hlt
  rw [eq_div_iff (ne_of_gt hpos)] at hslope
  unfold diagonalGap
  nlinarith

private theorem neg_of_le_zero_of_neg_deriv
    {φ : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hdiff : ∀ s ∈ Icc x y, DifferentiableAt ℝ φ s)
    (hsign : ∀ s ∈ Icc x y, φ s ≤ 0 → deriv φ s < 0)
    (hx0 : φ x ≤ 0) :
    φ y < 0 := by
  have hex_x1 : ∃ x₁ ∈ Ioo x y, φ x₁ < 0 := by
    rcases lt_or_eq_of_le hx0 with h_lt | h_eq
    · have hcont := (hdiff x ⟨le_rfl, le_of_lt hxy⟩).continuousAt
      have hev := hcont.eventually (gt_mem_nhds h_lt)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨ε, hε, hball⟩ := hev
      let δ := min ((y - x) / 2) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_yx : δ ≤ (y - x) / 2 := min_le_left _ _
      have hδ_ε : δ ≤ ε / 2 := min_le_right _ _
      refine ⟨x + δ, ⟨by linarith, by linarith⟩, hball ?_⟩
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      linarith
    · have hd := (hdiff x ⟨le_rfl, le_of_lt hxy⟩).hasDerivAt
      have hneg := hsign x ⟨le_rfl, le_of_lt hxy⟩ hx0
      have hev := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (gt_mem_nhds hneg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨ε, hε, hball⟩ := hev
      let δ := min ((y - x) / 2) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_yx : δ ≤ (y - x) / 2 := min_le_left _ _
      have hδ_ε : δ ≤ ε / 2 := min_le_right _ _
      have hdist : dist (x + δ) x < ε := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
        linarith
      have hsl := hball hdist (show x + δ ≠ x by linarith)
      rw [slope_def_field, add_sub_cancel_left, h_eq, sub_zero, div_lt_iff₀ hδ_pos, zero_mul] at hsl
      exact ⟨x + δ, ⟨by linarith, by linarith⟩, hsl⟩
  obtain ⟨x₁, ⟨hxx₁, hx₁y⟩, hφx₁⟩ := hex_x1
  by_contra h_not
  have hφy : 0 ≤ φ y := not_lt.mp h_not
  let S : Set ℝ := {s : ℝ | (x₁ ≤ s ∧ s ≤ y) ∧ 0 ≤ φ s}
  have hyS : y ∈ S := ⟨⟨le_of_lt hx₁y, le_rfl⟩, hφy⟩
  have hS_ne : S.Nonempty := ⟨y, hyS⟩
  have hS_bdd : BddBelow S := ⟨x₁, fun s hs => hs.1.1⟩
  let s₁ := sInf S
  have hx₁_le_s₁ : x₁ ≤ s₁ := le_csInf hS_ne (fun s hs => hs.1.1)
  have hs₁_le_y : s₁ ≤ y := csInf_le hS_bdd hyS
  have hs₁_mem_xy : s₁ ∈ Icc x y := ⟨le_trans (le_of_lt hxx₁) hx₁_le_s₁, hs₁_le_y⟩
  have hφs₁_nonneg : 0 ≤ φ s₁ := by
    by_contra h_neg_s₁
    have hlt0 : φ s₁ < 0 := lt_of_not_ge h_neg_s₁
    have hev := (hdiff s₁ hs₁_mem_xy).continuousAt.eventually (gt_mem_nhds hlt0)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt hS_ne (show sInf S < s₁ + ε by dsimp only [s₁]; linarith)
    have hs₁_le_u : s₁ ≤ u := csInf_le hS_bdd huS
    have hdist : dist u s₁ < ε := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hφu_neg : φ u < 0 := hball hdist
    linarith [huS.2]
  have hx₁_lt_s₁ : x₁ < s₁ := by
    refine lt_of_le_of_ne hx₁_le_s₁ ?_
    intro h_eq
    rw [← h_eq] at hφs₁_nonneg
    linarith
  have h_left_neg : ∀ u ∈ Ioo x₁ s₁, φ u < 0 := by
    rintro u ⟨hux₁, hus₁⟩
    by_contra h_ge
    have huS : u ∈ S := ⟨⟨le_of_lt hux₁, le_trans (le_of_lt hus₁) hs₁_le_y⟩, not_lt.mp h_ge⟩
    exact not_lt_of_ge (csInf_le hS_bdd huS) hus₁
  have hφs₁_le : φ s₁ ≤ 0 := by
    by_contra h_pos_s₁
    have hgt0 : 0 < φ s₁ := lt_of_not_ge h_pos_s₁
    have hev := (hdiff s₁ hs₁_mem_xy).continuousAt.eventually (lt_mem_nhds hgt0)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    let δ := min ((s₁ - x₁) / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_sx : δ ≤ (s₁ - x₁) / 2 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 2 := min_le_right _ _
    have hdist : dist (s₁ - δ) s₁ < ε := by
      rw [Real.dist_eq]
      have hsub : s₁ - δ - s₁ = -δ := by ring
      rw [hsub, abs_neg, abs_of_pos hδ_pos]
      linarith
    have hpos_u : 0 < φ (s₁ - δ) := hball hdist
    have hneg_u : φ (s₁ - δ) < 0 := h_left_neg (s₁ - δ) ⟨by linarith, by linarith⟩
    linarith
  have hφs₁_eq : φ s₁ = 0 := le_antisymm hφs₁_le hφs₁_nonneg
  have hd_s₁ := (hdiff s₁ hs₁_mem_xy).hasDerivAt
  have hderiv_neg := hsign s₁ hs₁_mem_xy hφs₁_le
  have hev := (hasDerivAt_iff_tendsto_slope.mp hd_s₁).eventually (gt_mem_nhds hderiv_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  let δ := min ((s₁ - x₁) / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_sx : δ ≤ (s₁ - x₁) / 2 := min_le_left _ _
  have hδ_ε : δ ≤ ε / 2 := min_le_right _ _
  have hdist : dist (s₁ - δ) s₁ < ε := by
    rw [Real.dist_eq]
    have hsub : s₁ - δ - s₁ = -δ := by ring
    rw [hsub, abs_neg, abs_of_pos hδ_pos]
    linarith
  have hsl := hball hdist (show s₁ - δ ≠ s₁ by linarith)
  rw [slope_def_field, hφs₁_eq, sub_zero] at hsl
  have hsub_neg : (s₁ - δ) - s₁ < 0 := by linarith
  have hneg_u : φ (s₁ - δ) < 0 := h_left_neg (s₁ - δ) ⟨by linarith, by linarith⟩
  have hquot_pos : 0 < φ (s₁ - δ) / ((s₁ - δ) - s₁) := div_pos_of_neg_of_neg hneg_u hsub_neg
  linarith

theorem a16 : a16Spec := by
  intro _h_axis h_stab_th h_n09 h_n10 t m s₀ l₀ L h_diag h_stab h_L x y htx hxy hys₀
  have ht_pos : 0 < t := by
    rcases h_diag.1 with ⟨ht_lo, _⟩
    linarith
  have hm_pos : 0 < m := by
    rcases h_diag.2.1 with ⟨hm_lo, _⟩
    linarith
  have hs₀_lt_158 : s₀ < 158 / 1000 := by
    rcases h_stab.1 with ⟨_, hs₀_hi⟩
    linarith
  have hs₀_lt_half : s₀ < 1 / 2 := by linarith
  -- Match L with the profile from StabilityTheory to extract 0 ≤ radial s (L s) on [t, s₀]
  obtain ⟨_, L', hL'_prof, hL'_s₀, hL'_rad⟩ := h_stab_th.2 s₀ l₀ h_stab
  have hL_eq : ∀ s ∈ Ioc 0 (158 / 1000), L s = L' s := by
    intro s hs
    have hL'_pos : 0 < L' s := (hL'_prof.2 s hs).1
    have hL'_k : k (L' s) s = 0 := (hL'_prof.2 s hs).2.1
    exact (((h_L.2 s hs).2.2.2 (L' s) hL'_pos).mp hL'_k).symm
  have h_rad_nonneg : ∀ s ∈ Icc t s₀, 0 ≤ radial s (L s) := by
    rintro s ⟨hts, hss₀⟩
    have hs_ioc : s ∈ Ioc 0 (158 / 1000) := ⟨by linarith, by linarith⟩
    rw [hL_eq s hs_ioc]
    rcases lt_or_eq_of_le hss₀ with hlt | rfl
    · exact le_of_lt (hL'_rad s ⟨by linarith, hlt⟩)
    · rw [hL'_s₀, h_stab.2.2.1]
  -- Core propagation for any subinterval [u, v] ⊆ [t, s₀]
  have h_prop : ∀ u v : ℝ, t ≤ u → u < v → v ≤ s₀ →
      ∀ p, triangle p → z p < u ^ 2 → diagonalGap (L u) u p ≤ 0 → p ∈ softDeletion L v := by
    intro u v htu huv hvs₀ p hp_tri hzp hgap_u
    have hu_pos : 0 < u := lt_of_lt_of_le ht_pos htu
    have hzp_v : z p < v ^ 2 := lt_trans hzp (by nlinarith)
    refine ⟨hp_tri, hzp_v, ?_⟩
    refine neg_of_le_zero_of_neg_deriv (φ := fun s => diagonalGap (L s) s p) huv ?_ ?_ hgap_u
    · rintro s ⟨hus, hsv⟩
      have hs_ioo : s ∈ Ioo 0 (158 / 1000) := ⟨by linarith, by linarith⟩
      exact differentiableAt_diagonalGap_profile
        (h_L.1.differentiableAt (isOpen_Ioo.mem_nhds hs_ioo)) p
    · rintro s ⟨hus, hsv⟩ hgap_s
      have hs_icc : s ∈ Icc t s₀ := ⟨le_trans htu hus, le_trans hsv hvs₀⟩
      have hs_pos : 0 < s := lt_of_lt_of_le hu_pos hus
      have hs_ioc : s ∈ Ioc 0 (158 / 1000) := ⟨hs_pos, by linarith⟩
      have hLs_pos : 0 < L s := (h_L.2 s hs_ioc).1
      have hzp_s : z p < s ^ 2 := lt_of_lt_of_le hzp (by nlinarith)
      by_cases hnear : NearDiagonal s p
      · exact h_n09 t m s₀ l₀ L h_diag h_stab h_L s hs_icc (h_rad_nonneg s hs_icc)
          p hp_tri hzp_s hnear hgap_s
      · have hs_lt_p2 : s < p.2 := by
          by_contra h_le
          have hp2_le : p.2 ≤ s := not_lt.mp h_le
          have hpos_gap := diagonalGap_pos_of_le_s (le_of_lt hs_pos) hLs_pos
            (h_rad_nonneg s hs_icc) hp_tri hzp_s hp2_le
          linarith
        exact h_n10 t m s₀ l₀ L h_diag h_stab h_L s hs_icc p hp_tri hs_lt_p2 hzp_s hnear hgap_s
  have h_part1 := h_prop x y htx hxy hys₀
  refine ⟨h_part1, ?_⟩
  -- Prove strict volume increase: volume (softDeletion L x) < volume (softDeletion L y)
  have hx_pos : 0 < x := lt_of_lt_of_le ht_pos htx
  have hy_pos : 0 < y := lt_trans hx_pos hxy
  have hx_lt_half : x < 1 / 2 := lt_of_lt_of_le hxy (le_trans hys₀ (le_of_lt hs₀_lt_half))
  have hx_ioc : x ∈ Ioc 0 (158 / 1000) := ⟨hx_pos, by linarith⟩
  have hLx_pos : 0 < L x := (h_L.2 x hx_ioc).1
  have hend_tri : triangle endpoint := by
    unfold triangle DepthDomain endpoint
    norm_num
  have hend_t_gap : diagonalGap (L t) t endpoint = 0 := by
    have ht_ioc : t ∈ Ioc 0 (158 / 1000) := ⟨ht_pos, by linarith⟩
    have hLt_eq_m : L t = m := (((h_L.2 t ht_ioc).2.2.2 m hm_pos).mp h_diag.2.2.1).symm
    rw [hLt_eq_m]
    have hgap_t : gap m (square t) = 0 := h_diag.2.2.2
    unfold gap at hgap_t
    unfold diagonalGap
    linarith
  have hend_x_le : diagonalGap (L x) x (0, 1 / 2) ≤ 0 := by
    change diagonalGap (L x) x endpoint ≤ 0
    rcases lt_or_eq_of_le htx with hlt_tx | rfl
    · have hmem := h_prop t x le_rfl hlt_tx (le_trans (le_of_lt hxy) hys₀) endpoint hend_tri
        (by unfold z endpoint; nlinarith) (le_of_eq hend_t_gap)
      exact le_of_lt hmem.2.2
    · exact le_of_eq hend_t_gap
  have h0x_pos : 0 < diagonalGap (L x) x (0, x) := by
    refine diagonalGap_pos_of_le_s (le_of_lt hx_pos) hLx_pos
      (h_rad_nonneg x ⟨htx, le_trans (le_of_lt hxy) hys₀⟩)
      ⟨le_rfl, le_of_lt hx_pos, le_of_lt hx_lt_half⟩
      (by unfold z; nlinarith) le_rfl
  have h_axis_cont : ContinuousOn (fun b => diagonalGap (L x) x (0, b)) (Icc x (1 / 2)) :=
    ((continuous_diagonalGap (L x) x).comp (continuous_const.prodMk continuous_id)).continuousOn
  have h0_mem : (0 : ℝ) ∈ (fun b => diagonalGap (L x) x (0, b)) '' Icc x (1 / 2) :=
    intermediate_value_Icc' (le_of_lt hx_lt_half) h_axis_cont ⟨hend_x_le, le_of_lt h0x_pos⟩
  obtain ⟨b₀, ⟨hxb₀, hb₀_half⟩, hb₀_eq⟩ := h0_mem
  have hx_lt_b₀ : x < b₀ := by
    refine lt_of_le_of_ne hxb₀ ?_
    intro h_eq
    rw [← h_eq] at hb₀_eq
    linarith
  have hb₀_in_y : (0, b₀) ∈ softDeletion L y :=
    h_part1 (0, b₀) ⟨le_rfl, le_trans (le_of_lt hx_pos) hxb₀, hb₀_half⟩
      (by unfold z; nlinarith) (le_of_eq hb₀_eq)
  have hb₀_y_neg : diagonalGap (L y) y (0, b₀) < 0 := hb₀_in_y.2.2
  have hy_axis_cont : Continuous (fun b : ℝ => diagonalGap (L y) y (0, b)) :=
    (continuous_diagonalGap (L y) y).comp (continuous_const.prodMk continuous_id)
  have hev_y := hy_axis_cont.continuousAt.eventually (gt_mem_nhds hb₀_y_neg)
  rw [Metric.eventually_nhds_iff] at hev_y
  obtain ⟨ε₁, hε₁, hball₁⟩ := hev_y
  let η := min ((b₀ - x) / 2) (ε₁ / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_bx : η ≤ (b₀ - x) / 2 := min_le_left _ _
  have hη_ε₁ : η ≤ ε₁ / 2 := min_le_right _ _
  let b₁ := b₀ - η
  have hx_lt_b₁ : x < b₁ := by dsimp only [b₁]; linarith
  have hb₁_lt_b₀ : b₁ < b₀ := by dsimp only [b₁]; linarith
  have hb₁_pos : 0 < b₁ := lt_trans hx_pos hx_lt_b₁
  have hb₁_lt_half : b₁ < 1 / 2 := lt_of_lt_of_le hb₁_lt_b₀ hb₀_half
  have hb₁_x_pos : 0 < diagonalGap (L x) x (0, b₁) := by
    have h_anti : diagonalGap (L x) x (0, b₀) < diagonalGap (L x) x (0, b₁) :=
      strictAntiOn_axis_diagonalGap (v := L x) (s := x) hLx_pos
        ⟨le_of_lt hb₁_pos, le_of_lt hb₁_lt_half⟩
        ⟨le_trans (le_of_lt hb₁_pos) (le_of_lt hb₁_lt_b₀), hb₀_half⟩ hb₁_lt_b₀
    linarith
  have hb₁_y_neg : diagonalGap (L y) y (0, b₁) < 0 := by
    refine hball₁ ?_
    rw [Real.dist_eq]
    have hsub : b₁ - b₀ = -η := by dsimp only [b₁]; ring
    rw [hsub, abs_neg, abs_of_pos hη_pos]
    linarith
  let W : Set Param := {p : Param | 0 < diagonalGap (L x) x p} ∩
    ({p : Param | z p < y ^ 2} ∩ {p : Param | diagonalGap (L y) y p < 0})
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const (continuous_diagonalGap (L x) x)).inter
      ((isOpen_lt (continuous_fst.mul continuous_snd) continuous_const).inter
        (isOpen_lt (continuous_diagonalGap (L y) y) continuous_const))
  have h0b₁_W : ((0 : ℝ), b₁) ∈ W :=
    ⟨hb₁_x_pos, show (0 : ℝ) * b₁ < y ^ 2 by nlinarith, hb₁_y_neg⟩
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hW_open (0, b₁) h0b₁_W
  let δ := min (ε₂ / 2) (min (b₁ / 2) ((1 / 2 - b₁) / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ_ε₂ : δ ≤ ε₂ / 2 := min_le_left _ _
  have hδ_b₁ : δ ≤ b₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_half : δ ≤ (1 / 2 - b₁) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  let R : Set Param := Icc 0 δ ×ˢ Icc b₁ (b₁ + δ)
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hR_props : R ⊆ softDeletion L y ∧ Disjoint (softDeletion L x) R := by
    have hR_in : ∀ p ∈ R, triangle p ∧ p ∈ W := by
      rintro p ⟨⟨hp1_lo, hp1_hi⟩, ⟨hp2_lo, hp2_hi⟩⟩
      refine ⟨⟨hp1_lo, by linarith, by linarith⟩, hball₂ ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hd1 : |p.1 - 0| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hd2 : |p.2 - b₁| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
      exact lt_of_le_of_lt (max_le hd1 hd2) (by linarith)
    refine ⟨fun p hp => ⟨(hR_in p hp).1, (hR_in p hp).2.2.1, (hR_in p hp).2.2.2⟩,
      Set.disjoint_left.mpr ?_⟩
    intro p hpHx hpR
    have hneg : diagonalGap (L x) x p < 0 := hpHx.2.2
    have hpos : 0 < diagonalGap (L x) x p := (hR_in p hpR).2.1
    linarith
  have hHx_sub_Hy : softDeletion L x ⊆ softDeletion L y :=
    fun p ⟨hp1, hp2, hp3⟩ => h_part1 p hp1 hp2 (le_of_lt hp3)
  have h_union_sub : softDeletion L x ∪ R ⊆ softDeletion L y :=
    union_subset hHx_sub_Hy hR_props.1
  have h_sum_le : volume (softDeletion L x) + volume R ≤ volume (softDeletion L y) := by
    rw [← measure_union hR_props.2 hR_meas]
    exact measure_mono h_union_sub
  have hR_vol : volume R = ENNReal.ofReal δ * ENNReal.ofReal δ := by
    dsimp only [R]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    have h1 : δ - 0 = δ := by ring
    have h2 : b₁ + δ - b₁ = δ := by ring
    rw [h1, h2]
  have hR_pos : 0 < volume R := by
    rw [hR_vol]
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr hδ_pos))
      (ne_of_gt (ENNReal.ofReal_pos.mpr hδ_pos))
  have hHx_ne_top : volume (softDeletion L x) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (fun p hp => hp.1)) volume_domain_lt_top)
  have h_strict_add : volume (softDeletion L x) < volume (softDeletion L x) + volume R := by
    conv_lhs => rw [← add_zero (volume (softDeletion L x))]
    exact ENNReal.add_lt_add_left hHx_ne_top hR_pos
  exact lt_of_lt_of_le h_strict_add h_sum_le

end FivePointMonotone.Solutions.PhaseDiagram.Domain

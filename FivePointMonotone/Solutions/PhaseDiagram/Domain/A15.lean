import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain Set Filter
open scoped Topology

noncomputable section

namespace A15

/-! E1 and E2. Work in the variable u = λs, removing the common
positive factor exp (-λs) from the two kernels. -/

private lemma slope_point {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, f b - f a = d c * (b - a) := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f d hab
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  exact ⟨c, hc, ((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩

private lemma rise {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    {a b : ℝ} (hab : a < b) (hp : ∀ x ∈ Ioo a b, 0 < d x) : f a < f b := by
  obtain ⟨c, hc, he⟩ := slope_point hd hab
  exact sub_pos.mp (he.symm ▸ mul_pos (hp c hc) (sub_pos.mpr hab) :
    0 < f b - f a)

private lemma fall {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    {a b : ℝ} (hab : a < b) (hn : ∀ x ∈ Ioo a b, d x < 0) : f b < f a := by
  obtain ⟨c, hc, he⟩ := slope_point hd hab
  exact sub_neg.mp (he.symm ▸ mul_neg_of_neg_of_pos (hn c hc) (sub_pos.mpr hab) :
    f b - f a < 0)

private lemma normalized_k {s : ℝ} (hs : 0 < s) (x : ℝ) :
    k x s = Real.exp (x * -s) * hatK s (x*s) := by
  have he : Real.exp (x * (2*s^2 - 1)) =
      Real.exp (x * -s) * Real.exp (-hatQ s * (x*s)) := by
    rw [← Real.exp_add]
    congr 1
    unfold hatQ
    field_simp
    ring
  unfold k gaussian hatK
  rw [he]
  ring

private lemma normalized_radial {s : ℝ} (hs : 0 < s) (x : ℝ) :
    radial s x = Real.exp (x * -s) * hatD s (x*s) := by
  have he : Real.exp (x * (2*s^2 - 1)) =
      Real.exp (x * -s) * Real.exp (-hatQ s * (x*s)) := by
    rw [← Real.exp_add]
    congr 1
    unfold hatQ
    field_simp
    ring
  have hp : Real.exp (x * s^2) = Real.exp (x * -s) * Real.exp (hatP s * (x*s)) := by
    rw [← Real.exp_add]
    congr 1
    unfold hatP
    ring
  unfold radial gaussian hatD
  rw [he, hp]
  ring

private lemma q_anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : hatQ t ≤ hatQ s := by
  unfold hatQ
  linarith only [one_div_le_one_div_of_le hs hst, hst]

private def Ku (s u : ℝ) : ℝ :=
  1 + 4*s*(2*s - hatQ s*(1 + 2*s*u))*Real.exp (-hatQ s*u)

private def Du (s u : ℝ) : ℝ :=
  -2*s*(hatP s*Real.exp (hatP s*u) - hatQ s*Real.exp (-hatQ s*u))

private def Kuu (s u : ℝ) : ℝ :=
  4*s*hatQ s*(hatQ s*(1+2*s*u)-4*s)*Real.exp (-hatQ s*u)

private def Duu (s u : ℝ) : ℝ :=
  -2*s*((hatP s)^2*Real.exp (hatP s*u) + (hatQ s)^2*Real.exp (-hatQ s*u))

private lemma der_K (s u : ℝ) : HasDerivAt (hatK s) (Ku s u) u := by
  have h := hasDerivAt_id' u
  unfold hatK Ku
  refine ((h.sub_const 1).fun_add
    ((((h.const_mul (2*s)).const_add 1).const_mul (4*s)).fun_mul
      (h.const_mul (-hatQ s)).exp)).congr_deriv ?_
  ring

private lemma der_D (s u : ℝ) : HasDerivAt (hatD s) (Du s u) u := by
  have h := hasDerivAt_id' u
  unfold hatD Du
  refine ((((h.const_mul (hatP s)).exp.fun_add (h.const_mul (-hatQ s)).exp).const_mul
    (2*s)).const_sub 1).congr_deriv ?_
  ring

private lemma der_Ku (s u : ℝ) : HasDerivAt (Ku s) (Kuu s u) u := by
  have h := hasDerivAt_id' u
  unfold Ku Kuu
  refine (((((((h.const_mul (2*s)).const_add 1).const_mul (hatQ s)).const_sub
    (2*s)).const_mul (4*s)).fun_mul (h.const_mul (-hatQ s)).exp).const_add 1).congr_deriv ?_
  ring

private lemma der_Du (s u : ℝ) : HasDerivAt (Du s) (Duu s u) u := by
  have h := hasDerivAt_id' u
  unfold Du Duu
  refine ((((h.const_mul (hatP s)).exp.const_mul (hatP s)).fun_sub
    ((h.const_mul (-hatQ s)).exp.const_mul (hatQ s))).const_mul (-2*s)).congr_deriv ?_
  ring

private lemma stable_bounds {s l : ℝ} (hc : stableCritical s l) :
    s ∈ Ioo (1577/10000) (158/1000) ∧ 0 < l := by
  exact ⟨⟨by linarith only [hc.1.1], by linarith only [hc.1.2]⟩,
    by linarith only [hc.2.1.1]⟩

private lemma stable_zeros {s l : ℝ} (hc : stableCritical s l) :
    hatK s (l*s) = 0 ∧ hatD s (l*s) = 0 := by
  have hs : 0 < s := by linarith only [(stable_bounds hc).1.1]
  have hk := hc.2.2.2
  have hd := hc.2.2.1
  rw [normalized_k hs] at hk
  rw [normalized_radial hs] at hd
  exact ⟨(mul_eq_zero.mp hk).resolve_left (Real.exp_pos _).ne',
    (mul_eq_zero.mp hd).resolve_left (Real.exp_pos _).ne'⟩

/-! The unique simple positive zero of the normalized kernel. -/

private lemma Ku_increasing {s a b : ℝ} (hs : s ∈ Ioc 0 (158/1000))
    (ha : 0 ≤ a) (hab : a < b) : Ku s a < Ku s b := by
  obtain ⟨hs, hs'⟩ := hs
  have hq : 4*s < hatQ s := by
    have h := q_anti hs hs'
    norm_num [hatQ] at h ⊢
    linarith
  have hq' : 0 < hatQ s := by linarith
  refine rise (der_Ku s) hab ?_
  intro x hx
  have hx' := ha.trans_lt hx.1
  have hp : 0 < hatQ s*(1 + 2*s*x) - 4*s := by
    linarith only [hq, show 0 < hatQ s*(2*s*x) by positivity]
  unfold Kuu
  positivity

private lemma K_zero_neg {s : ℝ} (hs : s ∈ Ioc 0 (158/1000)) : hatK s 0 < 0 := by
  simp only [hatK, mul_zero, Real.exp_zero, add_zero, mul_one]
  linarith only [hs.2]

private lemma root_exists {s : ℝ} (hs : s ∈ Ioc 0 (158/1000)) :
    ∃ u ∈ Ioo 0 1, hatK s u = 0 := by
  have hpos : 0 < hatK s 1 := by
    have h := hs.1
    simp only [hatK, sub_self, zero_add]
    positivity
  exact intermediate_value_Ioo zero_le_one
    (show ContinuousOn (hatK s) _ from fun u _ =>
      (der_K s u).continuousAt.continuousWithinAt) ⟨K_zero_neg hs, hpos⟩

private def U (s : ℝ) : ℝ :=
  if hs : s ∈ Ioc 0 (158/1000) then (root_exists hs).choose else 0

private lemma U_spec {s : ℝ} (hs : s ∈ Ioc 0 (158/1000)) :
    U s ∈ Ioo 0 1 ∧ hatK s (U s) = 0 := by
  rw [U, dite_eq_left hs]
  exact (root_exists hs).choose_spec

private lemma root_der_pos {s u : ℝ} (hs : s ∈ Ioc 0 (158/1000))
    (hu : 0 < u) (hz : hatK s u = 0) : 0 < Ku s u := by
  obtain ⟨v, hv, he⟩ := slope_point (der_K s) hu
  have hp : 0 < Ku s v := by
    exact pos_of_mul_pos_left (he ▸ sub_pos.mpr ((K_zero_neg hs).trans_eq hz.symm) :
      0 < Ku s v * (u - 0)) (sub_pos.mpr hu).le
  exact hp.trans (Ku_increasing hs hv.1.le hv.2)

private lemma K_after_root {s u v : ℝ} (hs : s ∈ Ioc 0 (158/1000))
    (hu : 0 < u) (hz : hatK s u = 0) (huv : u < v) : 0 < hatK s v := by
  rw [← hz]
  exact rise (der_K s) huv fun x hx =>
    (root_der_pos hs hu hz).trans (Ku_increasing hs hu.le hx.1)

private lemma root_unique {s u : ℝ} (hs : s ∈ Ioc 0 (158/1000))
    (hu : 0 < u) (hz : hatK s u = 0) : u = U s := by
  obtain ⟨hv, hz'⟩ := U_spec hs
  rcases lt_trichotomy u (U s) with h|h|h
  · exact False.elim ((K_after_root hs hu hz h).ne' hz')
  · exact h
  · exact False.elim ((K_after_root hs hv.1 hz' h).ne' hz)

private lemma K_depth_mono {s t u : ℝ} (hs : 0 < s) (hst : s ≤ t) (hu : 0 ≤ u) :
    hatK s u ≤ hatK t u := by
  have ht := hs.trans_le hst
  have hm := mul_le_mul_of_nonneg_right (neg_le_neg (q_anti hs hst)) hu
  unfold hatK
  refine add_le_add_right ?_ _
  exact mul_le_mul (mul_le_mul (by linarith : 4*s ≤ 4*t)
    (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith : 2*s ≤ 2*t) hu) 1)
      (by positivity) (by positivity)) (Real.exp_le_exp.mpr hm)
        (Real.exp_pos _).le (by positivity)

private lemma U_lower {s t u : ℝ} (hs : s ∈ Ioc 0 (158/1000))
    (hst : s ≤ t) (hu : 0 ≤ u) (hn : hatK t u < 0) : u < U s := by
  have hn' := (K_depth_mono hs.1 hst hu).trans_lt hn
  obtain ⟨hv, hz⟩ := U_spec hs
  rcases lt_trichotomy u (U s) with h|h|h
  · exact h
  · exact False.elim (hn'.ne (h ▸ hz))
  · exact False.elim ((K_after_root hs hv.1 hz h).not_gt hn')

/-- A simple scalar root gives a differentiable local choice. We use the
scalar specialization of the implicit function theorem as in N04. -/
private lemma implicit_root {F : ℝ × ℝ → ℝ} {a b d : ℝ}
    (hc : ContDiffAt ℝ 1 F (a, b)) (hz : F (a, b) = 0)
    (hd : HasDerivAt (fun y => F (a, y)) d b) (hne : d ≠ 0) :
    ∃ ψ : ℝ → ℝ, ψ a = b ∧ DifferentiableAt ℝ ψ a ∧ ∀ᶠ x in 𝓝 a, F (x, ψ x) = 0 := by
  have hpartial : fderiv ℝ F (a, b) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      ContinuousLinearMap.toSpanSingleton ℝ d :=
    ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp b
      (hasFDerivAt_prodMk_right a b)).unique hd.hasFDerivAt
  have hi : (fderiv ℝ F (a, b) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hpartial]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := ContinuousLinearMap.toSpanSingleton ℝ d⁻¹)
    · ext
      simp [ContinuousLinearMap.toSpanSingleton_apply, hne]
    · ext
      simp [ContinuousLinearMap.toSpanSingleton_apply, hne]
  exact ⟨hc.implicitFunction one_ne_zero hi, hc.implicitFunction_apply_self one_ne_zero hi,
    (hc.contDiffAt_implicitFunction one_ne_zero hi).differentiableAt one_ne_zero,
    (hc.eventually_apply_implicitFunction one_ne_zero hi).mono fun _ hx => hx.trans hz⟩

private lemma curve_der {F : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {a : ℝ}
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (a, v a))
    (hv : DifferentiableAt ℝ v a) :
    HasDerivAt (fun t => F t (v t))
      (deriv (fun t => F t (v a)) a + deriv (F a) (v a) * deriv v a) a := by
  let M := fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (a, v a)
  have h₁ : deriv (fun t => F t (v a)) a = M (1, 0) :=
    (hf.hasFDerivAt.comp_hasDerivAt_of_eq a ((hasDerivAt_id' a).prodMk (hasDerivAt_const a (v a))) rfl).deriv
  have h₂ : deriv (F a) (v a) = M (0, 1) :=
    (hf.hasFDerivAt.comp_hasDerivAt_of_eq (v a) ((hasDerivAt_const (v a) a).prodMk (hasDerivAt_id' (v a))) rfl).deriv
  refine (hf.hasFDerivAt.comp_hasDerivAt_of_eq a
    ((hasDerivAt_id' a).prodMk hv.hasDerivAt) rfl).congr_deriv ?_
  change M (1, deriv v a) = _
  rw [h₁, h₂, mul_comm (M _), ← smul_eq_mul, ← map_smul, ← map_add]
  simp

private lemma K_smooth {s : ℝ} (hs : 0 < s) (u : ℝ) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => hatK p.1 p.2) (s,u) := by
  unfold hatK hatQ
  fun_prop (disch := exact hs.ne')

private lemma D_smooth {s : ℝ} (hs : 0 < s) (u : ℝ) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => hatD p.1 p.2) (s,u) := by
  unfold hatD hatQ hatP
  fun_prop (disch := exact hs.ne')

private lemma U_diff {s : ℝ} (hs : s ∈ Ioo 0 (158/1000)) : DifferentiableAt ℝ U s := by
  have hs' := Ioo_subset_Ioc_self hs
  obtain ⟨hu, hz⟩ := U_spec hs'
  obtain ⟨ψ, he, hd, hz'⟩ := implicit_root (K_smooth hs.1 (U s)) hz (der_K s (U s))
    (root_der_pos hs' hu.1 hz).ne'
  have hψ : 0 < ψ s := he.symm ▸ hu.1
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs, hd.continuousAt.eventually (lt_mem_nhds hψ), hz']
    with t ht hp hr
  exact (root_unique (Ioo_subset_Ioc_self ht) hp hr).symm

private lemma D_curve_der {s : ℝ} (hs : s ∈ Ioo 0 (158/1000)) :
    HasDerivAt (fun t => hatD t (U t))
      (deriv (fun t => hatD t (U s)) s -
        deriv (hatD s) (U s) * deriv (fun t => hatK t (U s)) s / deriv (hatK s) (U s)) s := by
  have hU := U_diff hs
  have hk := curve_der (F := hatK) ((K_smooth hs.1 (U s)).differentiableAt one_ne_zero) hU
  have hz : HasDerivAt (fun t => hatK t (U t)) 0 s := by
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact (U_spec (Ioo_subset_Ioc_self ht)).2
  have h₁ := hk.unique hz
  have hs' := Ioo_subset_Ioc_self hs
  have hne : deriv (hatK s) (U s) ≠ 0 := by
    rw [(der_K s _).deriv]
    exact (root_der_pos hs' (U_spec hs').1.1 (U_spec hs').2).ne'
  refine (curve_der (F := hatD) (D_smooth hs.1 (U s)) hU).congr_deriv ?_
  field_simp
  linear_combination deriv (hatD s) (U s) * h₁

private lemma D_small_depth (cal : StabilityCalibration) {t : ℝ}
    (ht : t ∈ Ioc 0 (155/1000)) : 0 < hatD t (U t) := by
  have ht' : t ∈ Ioc 0 (158/1000) := ⟨ht.1, by linarith only [ht.2]⟩
  have hU := (U_spec ht').1
  have hu := U_lower ht' ht.2 (by norm_num) cal.2.1
  have hp : hatP t * U t ≤ hatP (155/1000) := by
    refine (mul_le_of_le_one_right ?_ hU.2.le).trans ?_
    · unfold hatP
      linarith only [ht.1]
    · unfold hatP
      linarith only [ht.2]
  have hq : -hatQ t * U t ≤ -hatQ (155/1000) * (99/100) := by
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul (q_anti ht.1 ht.2) hu.le (by norm_num)
      ((show 0 ≤ hatQ (155/1000) by norm_num [hatQ]).trans (q_anti ht.1 ht.2))
  unfold hatD
  refine sub_pos.mpr (lt_of_le_of_lt ?_ cal.2.2.1)
  exact mul_le_mul (by linarith only [ht.2])
    (add_le_add (Real.exp_le_exp.mpr hp) (Real.exp_le_exp.mpr hq)) (by positivity) (by norm_num)

private lemma D_below (cal : StabilityCalibration) {s l : ℝ} (hc : stableCritical s l)
    {t : ℝ} (ht : t ∈ Ioo 0 s) : 0 < hatD t (U t) := by
  rcases le_or_gt t (155/1000) with h|h
  · exact D_small_depth cal ⟨ht.1, h⟩
  obtain ⟨⟨hs, hs'⟩, hl⟩ := stable_bounds hc
  have hsp : 0 < s := ht.1.trans ht.2
  have hu := root_unique ⟨hsp, hs'.le⟩ (mul_pos hl hsp) (stable_zeros hc).1
  have hdom : ∀ x ∈ Icc t s, x ∈ Ioo 0 (158/1000) := fun x hx =>
    ⟨ht.1.trans_le hx.1, hx.2.trans_lt hs'⟩
  have hmono : StrictAntiOn (fun x => hatD x (U x)) (Icc t s) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x hx => (D_curve_der (hdom x hx)).continuousAt.continuousWithinAt)
    intro x hx
    have hxs := interior_subset hx
    have hx' := hdom x hxs
    have hx'' := Ioo_subset_Ioc_self hx'
    rw [(D_curve_der hx').deriv]
    exact (cal.2.2.2.1 x ⟨(h.trans_le hxs.1).le, hx''.2⟩ (U x)
      ⟨(U_lower hx'' hx''.2 (by norm_num) cal.1).le, (U_spec hx'').1.2.le⟩).2
  have hlt := hmono (left_mem_Icc.mpr ht.2.le) (right_mem_Icc.mpr ht.2.le) ht.2
  simpa only [← hu, (stable_zeros hc).2] using hlt

private def profile (s : ℝ) : ℝ := U s / s

private lemma profile_mul {s : ℝ} (hs : 0 < s) : profile s * s = U s :=
  div_mul_cancel₀ _ hs.ne'

private lemma k_iff_profile {s x : ℝ} (hs : s ∈ Ioc 0 (158/1000)) (hx : 0 < x) :
    k x s = 0 ↔ x = profile s := by
  rw [normalized_k hs.1, mul_eq_zero, or_iff_right (Real.exp_pos _).ne', profile,
    eq_div_iff hs.1.ne']
  exact ⟨root_unique hs (mul_pos hx hs.1), fun h => h.symm ▸ (U_spec hs).2⟩

private lemma profile_spec : softDiagonalProfile profile := by
  constructor
  · intro s hs
    exact ((U_diff hs).div (differentiableAt_id (x := s)) hs.1.ne').differentiableWithinAt
  intro s hs
  obtain ⟨hu, hz⟩ := U_spec hs
  have hp : 0 < profile s := div_pos hu.1 hs.1
  refine ⟨hp, (k_iff_profile hs hp).mpr rfl, ?_, fun _ hx => k_iff_profile hs hx⟩
  have h := hasDerivAt_id' (profile s)
  have hk := (der_K s (U s)).comp_of_eq (profile s) (h.mul_const s) (profile_mul hs.1).symm
  have he : (fun x => k x s) =
      fun x => Real.exp (x * -s) * hatK s (x*s) := funext (normalized_k hs.1)
  simp only [Function.comp_def] at hk
  rw [he, ((h.mul_const (-s)).exp.fun_mul hk).deriv]
  simp only [profile_mul hs.1, hz, mul_zero, zero_add, one_mul]
  exact mul_pos (Real.exp_pos _) (mul_pos (root_der_pos hs hu.1 hz) hs.1)

private lemma profile_at_stable (cal : StabilityCalibration) {s l : ℝ}
    (hc : stableCritical s l) :
    ∃ L, softDiagonalProfile L ∧ L s = l ∧ ∀ t ∈ Ioo 0 s, 0 < radial t (L t) := by
  obtain ⟨⟨hs, hs'⟩, hl⟩ := stable_bounds hc
  refine ⟨profile, profile_spec, ((k_iff_profile ⟨by linarith, hs'.le⟩ hl).mp hc.2.2.2).symm, ?_⟩
  intro t ht
  rw [normalized_radial ht.1, profile_mul ht.1]
  exact mul_pos (Real.exp_pos _) (D_below cal hc ht)

/-! For the normalized separating function F the sign of the second derivative
is the sign of an exponential tilt of an affine function minus a constant. -/

private def tilt (A B v u : ℝ) : ℝ := (A+B*u)*Real.exp (-v*u)

private lemma der_tilt (A B v u : ℝ) : HasDerivAt (tilt A B v)
    ((B-v*(A+B*u))*Real.exp (-v*u)) u := by
  have h := hasDerivAt_id' u
  exact (((h.const_mul B).const_add A).fun_mul (h.const_mul (-v)).exp).congr_deriv (by ring)

private def F (s g u : ℝ) : ℝ := hatK s u + g * hatD s u
private def Fu (s g u : ℝ) : ℝ := Ku s u + g * Du s u
private def Fuu (s g u : ℝ) : ℝ :=
  2*s*Real.exp (hatP s*u) *
    (tilt (stabilityA s g) (stabilityB s) (hatP s+hatQ s) u - g*(hatP s)^2)

private lemma der_F (s g u : ℝ) : HasDerivAt (F s g) (Fu s g u) u :=
  (der_K s u).fun_add ((der_D s u).const_mul g)

private lemma der_Fu (s g u : ℝ) : HasDerivAt (Fu s g) (Fuu s g u) u := by
  refine ((der_Ku s u).fun_add ((der_Du s u).const_mul g)).congr_deriv ?_
  have he : Real.exp (-hatQ s*u) =
      Real.exp (hatP s*u) * Real.exp (-(hatP s+hatQ s)*u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold Fuu tilt Kuu Duu stabilityA stabilityB
  rw [he]
  ring

private lemma F_zero {s g : ℝ} (hs : s ≤ 185/1000) (hg : g < 1) : F s g 0 < 0 := by
  have he : F s g 0 = (4*s-1)*(1-g) := by
    simp only [F, hatK, hatD, mul_zero, Real.exp_zero]
    ring
  rw [he]
  exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

private lemma F_scaled {s : ℝ} (hs : 0 < s) (g x : ℝ) :
    k x s + g * radial s x = Real.exp (x * -s) * F s g (x*s) := by
  rw [normalized_k hs, normalized_radial hs]
  unfold F
  ring

/-- Once the curvature is negative it stays negative. A second nonnegative
value before the double root would force a decrease of the first derivative
followed by an increase back to zero. -/
private lemma double_root_max {f d e : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    (he : ∀ x, HasDerivAt d (e x) x) {b : ℝ} (hb : 0 < b)
    (hzero : f 0 < 0) (hf : f b = 0) (hdz : d b = 0) (hen : e b < 0)
    (hpass : ∀ x y, 0 ≤ x → x < y → e x < 0 → e y < 0)
    {x : ℝ} (hx : 0 < x) (hne : x ≠ b) : f x < 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · by_contra! hfx
    obtain ⟨y, hy, hy'⟩ := slope_point hd hx
    obtain ⟨z, hz, hz'⟩ := slope_point hd h
    have hdy : 0 < d y := by
      apply pos_of_mul_pos_left _ (sub_pos.mpr hx).le
      rw [← hy']
      linarith only [hzero, hfx]
    have hdz' : d z ≤ 0 := by
      by_contra! hpos
      linarith only [mul_pos hpos (sub_pos.mpr h), hz', hf, hfx]
    obtain ⟨v, hv, hv'⟩ := slope_point he (hy.2.trans hz.1)
    have hev : e v < 0 := by
      apply neg_of_mul_neg_left _ (sub_pos.mpr (hy.2.trans hz.1)).le
      rw [← hv']
      linarith only [hdy, hdz']
    have hlt := fall he hz.2 fun t ht =>
      hpass v t (hy.1.trans hv.1).le (hv.2.trans ht.1) hev
    linarith only [hlt, hdz, hdz']
  · have hdec : ∀ t ∈ Ioo b x, d t < 0 := by
      intro t ht
      exact (fall he ht.1 fun y hy => hpass b y hb.le hy.1 hen).trans_eq hdz
    exact (fall hd h hdec).trans_eq hf

private lemma tilt_decrease {A B v x y : ℝ} (hB : 0 ≤ B) (hv : 0 < v)
    (hne : B-v*A < 0) (hx : 0 ≤ x) (hxy : x < y) :
    tilt A B v y < tilt A B v x := by
  refine fall (der_tilt A B v) hxy ?_
  intro t ht
  have ht' := hx.trans_lt ht.1
  exact mul_neg_of_neg_of_pos
    (by linarith only [hne, show 0 ≤ v*(B*t) by positivity]) (Real.exp_pos _)

private lemma gamma_bound (cal : StabilityCalibration) {s l : ℝ} (hc : stableCritical s l) :
    stabilityGamma s (l*s) ∈ Ioo (850/1000) (851/1000) :=
  (cal.2.2.2.2.1 s l hc).1

private lemma critical_F (cal : StabilityCalibration) {s l : ℝ} (hc : stableCritical s l)
    {u : ℝ} (hu : 0 < u) : F s (stabilityGamma s (l*s)) u ≤ 0 ∧
    (F s (stabilityGamma s (l*s)) u = 0 ↔ u = l*s) := by
  let b := l*s
  let g := stabilityGamma s b
  let A := stabilityA s g
  let B := stabilityB s
  let v := hatP s + hatQ s
  have hg : g ∈ Ioo (850/1000) (851/1000) := gamma_bound cal hc
  have hcert := cal.2.2.2.2.1 s l hc
  have hdec : B-v*A < 0 := hcert.2.2.1
  have hcurv : A+B*b-g*(hatP s)^2*Real.exp (v*b) < 0 := hcert.2.2.2
  obtain ⟨⟨hs₁, hs₂⟩, hl⟩ := stable_bounds hc
  have hs : 0 < s := by linarith only [hs₁]
  have hb : 0 < b := mul_pos hl hs
  have hv : 0 < v := by
    have hq : 0 < hatQ s := (show 0 < hatQ (158/1000) by norm_num [hatQ]).trans_le
      (q_anti hs hs₂.le)
    unfold v hatP
    positivity
  have hB : 0 ≤ B := by unfold B stabilityB; positivity
  have hzero : F s g b = 0 := by
    unfold F b
    rw [(stable_zeros hc).1, (stable_zeros hc).2, mul_zero, add_zero]
  have hd : Fu s g b = 0 := by
    have hne : Du s b ≠ 0 := by
      intro h
      have eq : g = 0 := by
        unfold g stabilityGamma
        rw [(der_D s b).deriv, h, div_zero]
      linarith only [eq, hg.1]
    unfold Fu g stabilityGamma
    rw [(der_K s b).deriv, (der_D s b).deriv, div_mul_cancel₀ _ hne]
    ring
  have hen : Fuu s g b < 0 := by
    apply mul_neg_of_pos_of_neg (by positivity)
    change tilt A B v b - _ < 0
    unfold tilt
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, sub_neg, div_lt_iff₀ (Real.exp_pos _)]
    exact sub_neg.mp hcurv
  have hpass : ∀ x y, 0 ≤ x → x < y → Fuu s g x < 0 → Fuu s g y < 0 := by
    intro x y hx hy hn
    unfold Fuu at hn ⊢
    apply mul_neg_of_pos_of_neg (by positivity)
    exact sub_neg.mpr ((tilt_decrease hB hv hdec hx hy).trans
      (sub_neg.mp (neg_of_mul_neg_right hn (by positivity))))
  change F s g u ≤ 0 ∧ (F s g u = 0 ↔ u = b)
  by_cases hub : u = b
  · exact ⟨(hub.symm ▸ hzero).le, iff_of_true (hub.symm ▸ hzero) hub⟩
  have hn := double_root_max (der_F s g) (der_Fu s g) hb
    (F_zero (by linarith only [hs₂]) (by linarith only [hg.2])) hzero hd hen hpass hu hub
  exact ⟨hn.le, iff_of_false hn.ne hub⟩

/-- The derivative of the tilt has the sign of a decreasing affine function,
so lower bounds at the two endpoints also hold in between. -/
private lemma tilt_floor {A B v a b c u : ℝ} (hB : 0 < B) (hv : 0 < v)
    (ha : c < tilt A B v a) (hb : c < tilt A B v b) (hu : u ∈ Ioo a b) :
    c < tilt A B v u := by
  rcases le_or_gt 0 (B-v*(A+B*u)) with h|h
  · refine ha.trans (rise (der_tilt A B v) hu.1 ?_)
    intro t ht
    have hm := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ht.2 hB) hv
    exact mul_pos (by linarith only [h, hm]) (Real.exp_pos _)
  · refine hb.trans (fall (der_tilt A B v) hu.2 ?_)
    intro t ht
    have hm := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ht.1 hB) hv
    exact mul_neg_of_neg_of_pos (by linarith only [h, hm]) (Real.exp_pos _)

private lemma short_curvature (cal : StabilityCalibration) {s g : ℝ}
    (hs : s ∈ Icc (1577/10000) (185/1000)) (hg : g ∈ Icc (850/1000) (851/1000))
    {u : ℝ} (hu : u ∈ Ioo 0 (2/5)) : 0 < Fuu s g u := by
  have hsp : 0 < s := by linarith only [hs.1]
  have hq : 0 < hatQ s :=
    (show 0 < hatQ (185/1000) by norm_num [hatQ]).trans_le (q_anti hsp hs.2)
  have hB : 0 < stabilityB s := by unfold stabilityB; positivity
  have hv : 0 < hatP s + hatQ s := by unfold hatP; positivity
  have hcert := cal.2.2.2.2.2.1 s hs g hg
  unfold Fuu
  refine mul_pos (by positivity) (sub_pos.mpr (tilt_floor hB hv ?_ ?_ hu))
  · simpa only [tilt, mul_zero, add_zero, Real.exp_zero, mul_one] using hcert.2.1
  · unfold tilt
    rw [mul_comm (stabilityB s), neg_mul, mul_comm (hatP s + hatQ s), ← neg_mul]
    exact hcert.2.2

private lemma short_neg (cal : StabilityCalibration) {s g : ℝ}
    (hs : s ∈ Icc (1577/10000) (185/1000)) (hg : g ∈ Icc (850/1000) (851/1000))
    (hend : F s g (2/5) < 0) {u : ℝ} (hu : u ∈ Ioo 0 (2/5)) : F s g u < 0 := by
  have hmono : ∀ x y, 0 ≤ x → x < y → y ≤ 2/5 → Fu s g x < Fu s g y :=
    fun _ _ hx hxy hy => rise (der_Fu s g) hxy fun _ ht =>
      short_curvature cal hs hg ⟨hx.trans_lt ht.1, ht.2.trans_le hy⟩
  rcases le_or_gt 0 (Fu s g u) with h|h
  · exact (rise (der_F s g) hu.2 fun _ ht =>
      h.trans_lt (hmono _ _ hu.1.le ht.1 ht.2.le)).trans hend
  · exact (fall (der_F s g) hu.1 fun _ ht =>
      (hmono _ _ ht.1.le ht.2 hu.2.le).trans h).trans
      (F_zero hs.2 (by linarith only [hg.2]))

/-! On the unbounded part u ≥ 2/5 use a single decreasing majorant for
the positive term of the depth derivative, after division by exp (p u). -/

private def majorant (u : ℝ) : ℝ := 23/10 + (186/10)*u + (86/10)*u^2

private def weighted (u : ℝ) : ℝ := majorant u * Real.exp (-(507/100)*u)

private lemma der_weighted (u : ℝ) : HasDerivAt weighted
    ((186/10 + (172/10)*u - (507/100)*majorant u) * Real.exp (-(507/100)*u)) u := by
  have h := hasDerivAt_id' u
  unfold weighted majorant
  refine ((((h.const_mul (186/10)).const_add (23/10)).fun_add
    ((h.fun_pow 2).const_mul (86/10))).fun_mul (h.const_mul (-(507/100))).exp).congr_deriv ?_
  norm_num
  ring

private lemma weighted_bound (cal : StabilityCalibration) {u : ℝ} (hu : 2/5 ≤ u) :
    weighted u < 17/10 := by
  have he : weighted (2/5) < 17/10 := cal.2.2.2.2.2.2.1
  rcases hu.eq_or_lt with h|h
  · exact h ▸ he
  refine (fall der_weighted h ?_).trans he
  intro x hx
  apply mul_neg_of_neg_of_pos _ (Real.exp_pos _)
  unfold majorant
  linarith only [hx.1, sq_nonneg x]

private def depthPoly (s g u : ℝ) : ℝ :=
  2*(2-g) + (16*s + 2*(1/s+2*s)*(2-g))*u + 8*(1+2*s^2)*u^2

private def Fs (s g u : ℝ) : ℝ :=
  -2*g*(1+s*u)*Real.exp (hatP s*u) + depthPoly s g u*Real.exp (-hatQ s*u)

private lemma der_Q {s : ℝ} (hs : 0 < s) :
    HasDerivAt hatQ (-(1/s^2+2)) s := by
  have h := hasDerivAt_id' s
  refine ((((hasDerivAt_const s (1 : ℝ)).fun_div h hs.ne').sub_const 1).fun_sub
    (h.const_mul 2)).congr_deriv ?_
  ring

set_option maxHeartbeats 600000 in
private lemma der_depth {s : ℝ} (hs : 0 < s) (g u : ℝ) :
    HasDerivAt (fun t => F t g u) (Fs s g u) s := by
  have h := hasDerivAt_id' s
  have hp : HasDerivAt hatP 1 s := h.const_add 1
  have e₁ := (hp.mul_const u).exp
  have e₂ := ((der_Q hs).fun_neg.mul_const u).exp
  have hk := (((h.const_mul 4).fun_mul
    (((h.const_mul 2).mul_const u).const_add 1)).fun_mul e₂).const_add (u-1)
  have hd := (((h.const_mul 2).fun_mul (e₁.fun_add e₂)).const_sub 1).const_mul g
  refine (hk.fun_add hd).congr_deriv ?_
  unfold Fs depthPoly
  field_simp
  ring

private lemma poly_bound {s g u : ℝ} (hs : s ∈ Icc (1577/10000) (185/1000))
    (hg : g ∈ Icc (850/1000) (851/1000)) (hu : 0 ≤ u) : depthPoly s g u ≤ majorant u := by
  have hsp : 0 < s := by linarith only [hs.1]
  have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1577/10000) hs.1
  have hlinear : 16*s + 2*(1/s+2*s)*(2-g) ≤ 186/10 := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [hg.1] : 2-g ≤ 115/100)
      (show 0 ≤ 2*(1/s+2*s) by positivity)
    linarith only [hmul, hdiv, hs.2]
  have hquad : 8*(1+2*s^2) ≤ 86/10 := by nlinarith only [hs.2, hsp]
  exact add_le_add (add_le_add (by linarith only [hg.1])
    (mul_le_mul_of_nonneg_right hlinear hu)) (mul_le_mul_of_nonneg_right hquad (sq_nonneg _))

private lemma long_decrease (cal : StabilityCalibration) {s g u : ℝ}
    (hs : s ∈ Icc (1577/10000) (185/1000)) (hg : g ∈ Icc (850/1000) (851/1000))
    (hu : 2/5 ≤ u) : Fs s g u < 0 := by
  have hsp : 0 < s := by linarith only [hs.1]
  have hup : 0 < u := by linarith only [hu]
  have hgp : 0 < g := by linarith only [hg.1]
  have hv : 507/100 ≤ hatP s + hatQ s := by
    unfold hatP hatQ
    linarith only [one_div_le_one_div_of_le hsp hs.2, hs.2]
  have hbound : depthPoly s g u * Real.exp (-(hatP s + hatQ s)*u) ≤ weighted u := by
    exact mul_le_mul (poly_bound hs hg hup.le)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hv) hup.le))
      (Real.exp_pos _).le (by unfold majorant; positivity)
  have he : Real.exp (-hatQ s*u) =
      Real.exp (-(hatP s + hatQ s)*u) * Real.exp (hatP s*u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold Fs
  rw [he, ← mul_assoc (depthPoly _ _ _), ← add_mul]
  apply mul_neg_of_neg_of_pos _ (Real.exp_pos _)
  linarith only [hbound.trans_lt (weighted_bound cal hu), hg.1,
    show 0 < g*(s*u) by positivity]

private lemma longer_neg (cal : StabilityCalibration) {s l t u : ℝ}
    (hc : stableCritical s l) (ht : t ∈ Ioc s (185/1000)) (hu : 2/5 ≤ u) :
    F t (stabilityGamma s (l*s)) u < 0 := by
  let g := stabilityGamma s (l*s)
  have hg : g ∈ Icc (850/1000) (851/1000) := Ioo_subset_Icc_self (gamma_bound cal hc)
  have hs₁ := (stable_bounds hc).1.1
  have hs : 0 < s := by linarith only [hs₁]
  have hm : StrictAntiOn (fun x => F x g u) (Icc s t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun _ hx => (der_depth (hs.trans_le hx.1) g u).continuousAt.continuousWithinAt)
    intro x hx
    have hx' := interior_subset hx
    rw [(der_depth (hs.trans_le hx'.1) g u).deriv]
    exact long_decrease cal ⟨hs₁.le.trans hx'.1, hx'.2.trans ht.2⟩ hg hu
  exact (hm (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1).trans_le
    (critical_F cal hc (by linarith only [hu])).1

private lemma larger_depth_neg (cal : StabilityCalibration) {s l t u : ℝ}
    (hc : stableCritical s l) (ht : t ∈ Ioc s (185/1000)) (hu : 0 < u) :
    F t (stabilityGamma s (l*s)) u < 0 := by
  rcases le_or_gt (2/5) u with h|h
  · exact longer_neg cal hc ht h
  exact short_neg cal ⟨((stable_bounds hc).1.1.trans ht.1).le, ht.2⟩
    (Ioo_subset_Icc_self (gamma_bound cal hc)) (longer_neg cal hc ht le_rfl) ⟨hu, h⟩

/-! Intermediate depths. The quadratic exponential bound at (29/100) q u
already suffices to prove positivity of the second derivative of J. -/

private def J (s u : ℝ) : ℝ :=
  2*s*Real.exp ((hatP s + hatQ s)*u) - u*Real.exp (hatQ s*u) - 2*s*(1+4*s*u)

private def Ju (s u : ℝ) : ℝ :=
  2*s*(hatP s+hatQ s)*Real.exp ((hatP s+hatQ s)*u) -
    (1+hatQ s*u)*Real.exp (hatQ s*u) - 8*s^2

private def Juu (s u : ℝ) : ℝ :=
  (2*s*(hatP s+hatQ s)^2*Real.exp (hatP s*u) - hatQ s*(2+hatQ s*u)) *
    Real.exp (hatQ s*u)

private lemma der_J (s u : ℝ) : HasDerivAt (J s) (Ju s u) u := by
  have h := hasDerivAt_id' u
  unfold J Ju
  refine ((((h.const_mul (hatP s + hatQ s)).exp.const_mul (2*s)).fun_sub
    (h.fun_mul (h.const_mul (hatQ s)).exp)).fun_sub
    (((h.const_mul (4*s)).const_add 1).const_mul (2*s))).congr_deriv ?_
  ring

private lemma der_Ju (s u : ℝ) : HasDerivAt (Ju s) (Juu s u) u := by
  have h := hasDerivAt_id' u
  unfold Ju Juu
  refine ((((h.const_mul (hatP s + hatQ s)).exp.const_mul (2*s*(hatP s + hatQ s))).fun_sub
    (((h.const_mul (hatQ s)).const_add 1).fun_mul (h.const_mul (hatQ s)).exp)).sub_const
    (8*s^2)).congr_deriv ?_
  rw [add_mul (hatP s), Real.exp_add]
  ring

private lemma mid_parameters {s : ℝ} (hs : s ∈ Icc (185/1000) (262/1000)) :
    0 < hatQ s ∧ (29/100)*hatQ s ≤ hatP s ∧
    (12/5)*hatQ s ≤ 2*s*(hatP s+hatQ s)^2 := by
  have hsp : 0 < s := by linarith only [hs.1]
  have hq : 0 < hatQ s :=
    (show 0 < hatQ (262/1000) by norm_num [hatQ]).trans_le (q_anti hsp hs.2)
  have hp : (29/100)*hatQ s ≤ hatP s := by
    have hmax : hatQ s ≤ 404/100 :=
      (q_anti (by norm_num) hs.1).trans (by norm_num [hatQ])
    unfold hatP
    linarith only [hmax, hs.1]
  have h₁ : 1861/1000 ≤ 2*s*(hatP s+hatQ s) := by
    rw [show 2*s*(hatP s+hatQ s) = 2*(1-s^2) by unfold hatP hatQ; field_simp; ring]
    nlinarith only [hs.2, hsp]
  have h₂ : (129/100)*hatQ s ≤ hatP s+hatQ s := by linarith only [hp]
  refine ⟨hq, hp, ?_⟩
  calc
    _ ≤ (1861/1000)*((129/100)*hatQ s) := by linarith only [hq]
    _ ≤ (2*s*(hatP s+hatQ s))*(hatP s+hatQ s) :=
      mul_le_mul h₁ h₂ (by positivity) (by linarith only [h₁])
    _ = _ := by ring

private lemma exp_quadratic {x y : ℝ} (hx : 0 ≤ x) (h : (29/100)*x ≤ y) :
    2+x < (12/5)*Real.exp y := by
  calc
    _ < (12/5)*(1+(29/100)*x+((29/100)*x)^2/2) := by
      linarith only [sq_nonneg (x-38/25), sq_nonneg x]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Real.quadratic_le_exp_of_nonneg (by positivity)).trans (Real.exp_le_exp.mpr h))
        (by norm_num)

private lemma mid_convex {s u : ℝ} (hs : s ∈ Icc (185/1000) (262/1000))
    (hu : 0 ≤ u) : 0 < Juu s u := by
  obtain ⟨hq, hp, hc⟩ := mid_parameters hs
  have he := exp_quadratic (mul_nonneg hq.le hu)
    (show (29/100)*(hatQ s*u) ≤ hatP s*u by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hp hu)
  unfold Juu
  refine mul_pos (sub_pos.mpr ?_) (Real.exp_pos _)
  calc
    _ < hatQ s*((12/5)*Real.exp (hatP s*u)) := mul_lt_mul_of_pos_left he hq
    _ = ((12/5)*hatQ s)*Real.exp (hatP s*u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

private lemma mid_neg {s u : ℝ} (hs : s ∈ Icc (185/1000) (262/1000))
    (hu : 0 < u) : F s 1 u < 0 := by
  have hsp : 0 < s := by linarith only [hs.1]
  have hstart : 0 < Ju s 0 := by
    have h0 : Ju s 0 = 1-10*s^2 := by
      simp only [Ju, mul_zero, Real.exp_zero, hatP, hatQ]
      field_simp
      ring
    rw [h0]
    nlinarith only [hs.2, hsp]
  have hpos : 0 < J s u := by
    have h0 : J s 0 = 0 := by simp only [J, mul_zero, Real.exp_zero]; ring
    rw [← h0]
    exact rise (der_J s) hu fun _ hx => hstart.trans
      (rise (der_Ju s) hx.1 fun _ hy => mid_convex hs hy.1.le)
  have he : J s u = -(Real.exp (hatQ s*u) * F s 1 u) := by
    unfold J F hatK hatD
    rw [add_mul (hatP s), Real.exp_add, neg_mul, Real.exp_neg]
    field_simp
    ring
  rw [he, neg_pos] at hpos
  exact neg_of_mul_neg_right hpos (Real.exp_pos _).le

/-! At and beyond 0.262 the normalized radial kernel alone is negative.
Its negative curvature propagates both endpoint derivative tests. -/

private lemma D_depth_anti {s t u : ℝ} (hs : 0 < s) (hst : s ≤ t) (hu : 0 ≤ u) :
    hatD t u ≤ hatD s u := by
  have ht := hs.trans_le hst
  have hp : hatP s ≤ hatP t := by unfold hatP; linarith
  have hq := neg_le_neg (q_anti hs hst)
  unfold hatD
  apply sub_le_sub_left
  exact mul_le_mul (by linarith)
    (add_le_add (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp hu))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hq hu))) (by positivity) (by positivity)

private lemma Du_decreasing {s x y : ℝ} (hs : 0 < s) (hxy : x < y) : Du s y < Du s x := by
  refine fall (der_Du s) hxy (fun t _ => ?_)
  unfold Duu hatP
  exact mul_neg_of_neg_of_pos (by linarith only [hs]) (by positivity)

private lemma tail_base (cal : StabilityCalibration) (u : ℝ) :
    hatD (262/1000) u < 0 := by
  let s : ℝ := 262/1000
  have hs : 0 < s := by norm_num [s]
  have he : StableTailTest = fun v => 1 - hatD s v := by
    ext v
    unfold StableTailTest hatD s
    ring
  obtain ⟨ha, hb, hmid⟩ := cal.2.2.2.2.2.2.2
  rw [he, ((der_D s _).const_sub 1).deriv, neg_neg_iff_pos] at ha
  rw [he, ((der_D s _).const_sub 1).deriv, neg_pos] at hb
  have hn : ∀ v ∈ Icc (167/1000) (169/1000), hatD s v < 0 := by
    intro v hv
    have h := hmid v hv
    rw [he] at h
    linarith only [h]
  rcases lt_or_ge u (167/1000) with h|h
  · exact (rise (der_D s) h fun _ ht => ha.trans (Du_decreasing hs ht.2)).trans
      (hn _ ⟨le_rfl, by norm_num⟩)
  rcases le_or_gt u (169/1000) with h'|h'
  · exact hn _ ⟨h,h'⟩
  exact (fall (der_D s) h' fun _ ht => (Du_decreasing hs ht.1).trans hb).trans
    (hn _ ⟨by norm_num, le_rfl⟩)

private lemma tail_radial (cal : StabilityCalibration) {t x : ℝ} (ht : 262/1000 ≤ t)
    (hx : 0 < x) : radial t x < 0 := by
  have hp : 0 < (262/1000 : ℝ) := by norm_num
  have ht' := hp.trans_le ht
  rw [normalized_radial ht']
  exact mul_neg_of_pos_of_neg (Real.exp_pos _)
    ((D_depth_anti hp ht (mul_pos hx ht').le).trans_lt (tail_base cal _))

private lemma support (cal : StabilityCalibration) {s l : ℝ} (hc : stableCritical s l) :
    StabilitySupportKernel s l := by
  have hs : 0 < s := by linarith only [(stable_bounds hc).1.1]
  refine ⟨stabilityGamma s (l*s), by linarith only [(gamma_bound cal hc).1], ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [F_scaled hs]
    obtain ⟨hn, he⟩ := critical_F cal hc (mul_pos hx hs)
    refine ⟨mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn, ?_⟩
    rw [mul_eq_zero, or_iff_right (Real.exp_pos _).ne', he]
    exact ⟨mul_right_cancel₀ hs.ne', fun h => congrArg (· * s) h⟩
  · intro t ht x hx
    have htp := hs.trans ht.1
    rw [F_scaled htp]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (larger_depth_neg cal hc ht (mul_pos hx htp))
  · intro t ht x hx
    have htp : 0 < t := by linarith only [ht.1]
    rw [← one_mul (radial t x), F_scaled htp]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (mid_neg ht (mul_pos hx htp))
  · exact fun _ ht _ hx => tail_radial cal ht.1 hx

private lemma stability_theory (n08 : n08Spec) : StabilityTheory :=
  ⟨n08.1, fun _ _ hc => ⟨support n08.2 hc, profile_at_stable n08.2 hc⟩⟩

end A15

/-! The integral first and second variations, and equality in the support bound. -/

namespace A15.Local

open MeasureTheory

variable {V : ℝ → ℝ} {ν : Measure ℝ} {a b t : ℝ}

/-- Spectral moments as functions of the inner product, as in A03. -/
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

private lemma weighted_integral (hν : gaussianSpectrum V ν) (ht : t < 1) :
    IntegralEq ν (fun l => l * gaussian l t) (M ν 1 t) := by
  unfold IntegralEq M
  simpa only [pow_one] using And.intro (hν.2.2.1 t ht 1)
    (rfl : (∫ l, l ^ (1 : ℕ) * gaussian l t ∂ν) = _)

private def J (ν : Measure ℝ) (x : ℝ) :=
  x * M ν 1 (-x) - 2 * x^2 * M ν 1 (2*x^2-1)

private lemma dJ (hν : gaussianSpectrum V ν) (ht : |t| < 1) :
    HasDerivAt (J ν) (-(∫ l, l * k l t ∂ν)) t ∧ Integrable (fun l => l * k l t) ν := by
  have h₁ := weighted_integral hν (neg_arg ht)
  have h₂ : IntegralEq ν (fun l => l^2 * gaussian l (-t)) (M ν 2 (-t)) :=
    ⟨hν.2.2.1 _ (neg_arg ht) 2, rfl⟩
  have h₃ := weighted_integral hν (pair_arg ht)
  have h₄ : IntegralEq ν (fun l => l^2 * gaussian l (2*t^2-1)) (M ν 2 (2*t^2-1)) :=
    ⟨hν.2.2.1 _ (pair_arg ht) 2, rfl⟩
  have hv := (((h₂.scale t).sub h₁).add ((h₃.add (h₄.scale (2*t^2))).scale (4*t))).congr
    (g := fun l => l * k l t) (by intro l; unfold k; ring)
  refine ⟨?_, hv.1⟩
  rw [hv.2]
  have df := hasDerivAt_id' t
  have dg := (df.fun_pow 2).const_mul 2
  have du := (moment_deriv hν 1 (neg_arg ht)).comp t df.fun_neg
  have dw := (moment_deriv hν 1 (pair_arg ht)).comp t (dg.sub_const 1)
  refine ((df.fun_mul du).fun_sub (dg.fun_mul dw)).congr_deriv ?_
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceAdd, Nat.reduceSub, pow_one]
  ring

/-- Only the right half of the splitting curve belongs to the ordered triangle. -/
private lemma curvature {F H : ℝ → ℝ} {c : ℝ}
    (hc : ContinuousAt F 0) (h : ∀ᶠ v in 𝓝[>] (0 : ℝ), F 0 ≤ F v ∧ HasDerivAt F (H v) v)
    (hz : H 0 = 0) (hd : HasDerivAt H c 0) : 0 ≤ c := by
  by_contra! hn
  have hh : ∀ᶠ v in 𝓝[>] (0 : ℝ), F 0 ≤ F v ∧ HasDerivAt F (H v) v ∧ H v < 0 := by
    filter_upwards [h, hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hn),
      self_mem_nhdsWithin] with v hv hv' (hv₀ : 0 < v)
    simp only [zero_add, hz, sub_zero, smul_eq_mul] at hv'
    exact ⟨hv.1, hv.2, neg_of_mul_neg_right hv' (inv_pos.mpr hv₀).le⟩
  obtain ⟨d, hd₀, hd'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  obtain ⟨e, he₀, hed⟩ := exists_between (show 0 < d from hd₀)
  obtain ⟨x, hx, hs⟩ := exists_hasDerivAt_eq_slope F H he₀
    (fun v hv => by
      rcases hv.1.eq_or_lt with rfl | hv₀
      · exact hc.continuousWithinAt
      · exact (hd' ⟨hv₀, hv.2.trans_lt hed⟩).2.1.continuousAt.continuousWithinAt)
    (fun _ hv => (hd' ⟨hv.1, hv.2.trans hed⟩).2.1)
  have hs' := (hd' ⟨hx.1, hx.2.trans hed⟩).2.2
  rw [hs] at hs'
  exact hs'.not_ge (div_nonneg (sub_nonneg.mpr (hd' ⟨he₀, hed⟩).1) (sub_nonneg.mpr he₀.le))

private lemma split_min (hν : gaussianSpectrum V ν)
    {Ω : Set Param} (ht : t ∈ Ioo (0:ℝ) (1/2)) (hi : relativeInterior Ω (square t))
    (hm : isMinOn (pullbackPotential V) Ω (square t)) :
    Integrable (fun l => l * k l t) ν ∧ 0 ≤ ∫ l, l * k l t ∂ν := by
  obtain ⟨U, ho, hu, hs⟩ := hi
  let f := fun v => t * Real.exp (-v)
  let g := fun v => t * Real.exp v
  let F := fun v => familyEnergy (pullbackPotential V) (f v, g v)
  let H := fun v => 2 * J ν (f v) - 2 * J ν (g v)
  have df (v) : HasDerivAt f (-f v) v := by
    exact ((hasDerivAt_id' v).fun_neg.exp.const_mul t).congr_deriv (by unfold f; ring)
  have dg (v) : HasDerivAt g (g v) v := (Real.hasDerivAt_exp v).const_mul _
  have f₀ : f 0 = t := by simp [f]
  have g₀ : g 0 = t := by simp [g]
  have ha := in_unit (Ioo_subset_Icc_self ht)
  have hh (v) (hf : |f v| < 1) (hg : |g v| < 1) : HasDerivAt F (H v) v := by
    refine (energy_deriv hν (df v) (dg v) hf hg).congr_deriv ?_
    simp only [H, grad, J, mul_comm (g v) (f v)]
    ring
  have hcp : ContinuousAt (fun v => (f v, g v)) 0 :=
    (df 0).continuousAt.prodMk_nhds (dg 0).continuousAt
  have hne : ∀ᶠ v in 𝓝[>] (0:ℝ), F 0 ≤ F v ∧ HasDerivAt F (H v) v := by
    have hU : U ∈ 𝓝 (f 0, g 0) := ho.mem_nhds (by rw [f₀,g₀]; exact hu)
    have hb := (dg 0).continuousAt.eventually (gt_mem_nhds (show g 0 < 1/2 by rw [g₀]; exact ht.2))
    filter_upwards [(nhdsWithin_le_nhds (hcp hU)),
      hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv (hg : g v < 1/2) (hv₀ : 0 < v)
    have hp : 0 ≤ f v := mul_nonneg ht.1.le (Real.exp_pos _).le
    have hl : f v ≤ g v := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_self hv₀.le)) ht.1.le
    refine ⟨?_, hh v (in_unit ⟨hp, hl.trans hg.le⟩) (in_unit ⟨hp.trans hl, hg.le⟩)⟩
    simp only [F, f₀, g₀]
    exact hm.2 _ (hs ⟨⟨hp,hl,hg.le⟩,hv⟩)
  obtain ⟨hd, hI⟩ := dJ hν ha
  have h₁ := (show HasDerivAt (J ν) _ (f 0) by rw [f₀]; exact hd).comp 0 (df 0)
  have h₂ := (show HasDerivAt (J ν) _ (g 0) by rw [g₀]; exact hd).comp 0 (dg 0)
  have dh : HasDerivAt H (4 * t * (∫ l, l * k l t ∂ν)) 0 := by
    refine ((h₁.const_mul 2).fun_sub (h₂.const_mul 2)).congr_deriv ?_
    rw [f₀,g₀]
    ring
  have hc := (hh 0 (f₀.symm ▸ ha) (g₀.symm ▸ ha)).continuousAt
  have hq := curvature hc hne (by simp only [H, f₀, g₀, sub_self]) dh
  exact ⟨hI, nonneg_of_mul_nonneg_right hq (mul_pos (by norm_num) ht.1)⟩

private lemma diag_min (hν : gaussianSpectrum V ν) (axes : AxisAndDepthDerivatives)
    {Ω : Set Param} (ht : t ∈ Ioo (0:ℝ) (1/2)) (hi : relativeInterior Ω (square t))
    (hm : isMinOn (pullbackPotential V) Ω (square t)) :
    IntegralEq ν (fun l => l * radial t l) 0 := by
  obtain ⟨U, ho, hu, hs⟩ := hi
  have hmin : IsLocalMin (fun x => familyEnergy (pullbackPotential V) (square x)) t := by
    have hc : ContinuousAt square t := continuousAt_id.prodMk_nhds continuousAt_id
    filter_upwards [hc (ho.mem_nhds hu), Ioo_mem_nhds ht.1 ht.2] with x hx hx'
    exact hm.2 _ (hs ⟨⟨hx'.1.le, le_rfl, hx'.2.le⟩,hx⟩)
  have ha := in_unit (Ioo_subset_Icc_self ht)
  have h₁ := weighted_integral hν (neg_arg ha)
  have h₂ := weighted_integral hν (cross_arg ha ha)
  have h₃ := weighted_integral hν (pair_arg ha)
  have hr := (h₁.sub ((h₂.add h₃).scale (2*t))).congr
    (g := fun l => l * radial t l) (by intro l; simp only [radial, pow_two]; ring)
  refine ⟨hr.1, ?_⟩
  have hz := hmin.deriv_eq_zero
  have hrad := (axes V ν hν).2.2 t (Ioo_subset_Icc_self ht)
  rw [hz] at hrad
  linarith

private lemma two_atoms {l : ℝ} (hν : gaussianSpectrum V ν) (hl : 0 < l)
    (hatoms : ∀ᵐ x ∂ν, x = 0 ∨ x = l) : endpointSpectrum l V := by
  have h₀ : Integrable (fun _ : ℝ => (1 : ℝ)) ν := by
    simpa [gaussian] using hν.2.2.1 0 (by norm_num) 0
  have h₁ : Integrable (fun x => x/l) ν := by
    simpa [gaussian] using (weighted_integral hν (show (0 : ℝ) < 1 by norm_num)).1.div_const l
  refine ⟨∫ x, 1-x/l ∂ν, ∫ x, x/l ∂ν, integral_nonneg_of_ae ?_, ?_, ?_⟩
  · filter_upwards [hatoms] with x hx
    rcases hx with rfl | rfl <;> simp [hl.ne']
  · rw [integral_div]
    exact div_pos (by simpa [M, gaussian] using moment_pos hν 1 (show (0:ℝ) < 1 by norm_num)) hl
  intro r hr
  have ht : 1-r/2 < 1 := by linarith
  have hV := hν.2.2.2 _ ht
  rw [pullbackPotential, show 2 - 2*(1-r/2) = r by ring] at hV
  rw [hV, ← integral_mul_const, ← integral_add (show Integrable (fun x => 1-x/l) ν from h₀.sub h₁) (h₁.mul_const _)]
  apply integral_congr_ae
  filter_upwards [hatoms] with x hx
  rcases hx with rfl | rfl <;> simp [distanceGaussian, gaussian, hl.ne']

/-- A weighted kernel which is nonpositive on the positive axis and has
nonnegative integral must vanish on the positive part of the spectrum. -/
private lemma vanishing (hν : gaussianSpectrum V ν) {f : ℝ → ℝ}
    (hf : Integrable (fun x => x * f x) ν) (hi : 0 ≤ ∫ x, x * f x ∂ν)
    (hn : ∀ x > 0, f x ≤ 0) : ∀ᵐ x ∂ν, x = 0 ∨ f x = 0 := by
  have hnn : 0 ≤ᵐ[ν] fun x => -(x * f x) := by
    filter_upwards [spectral_nonneg hν] with x hx
    rcases hx.eq_or_lt with rfl | hp
    · simp
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hx (hn _ hp))
  have hI : Integrable (fun x => -(x * f x)) ν := hf.neg
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hI).mp (le_antisymm
    (by rw [integral_neg]; exact neg_nonpos.mpr hi) (integral_nonneg_of_ae hnn))
  filter_upwards [hz] with x hx
  exact mul_eq_zero.mp (neg_eq_zero.mp hx)

private lemma strict_absurd (hν : gaussianSpectrum V ν) {f : ℝ → ℝ}
    (hf : Integrable (fun x => x * f x) ν) (hi : 0 ≤ ∫ x, x * f x ∂ν)
    (hn : ∀ x > 0, f x < 0) : False := by
  have hz : ∀ᵐ x ∂ν, ¬0 < x := by
    filter_upwards [vanishing hν hf hi (fun x h => (hn x h).le)] with x hx
    intro hp
    exact hx.elim hp.ne' (hn x hp).ne
  apply hν.2.1
  simpa only [ae_iff, not_not, Ioi] using hz

private lemma combine {γ : ℝ}
    (hr : IntegralEq ν (fun x => x * radial t x) 0)
    (hk : Integrable (fun x => x * k x t) ν ∧ 0 ≤ ∫ x, x * k x t ∂ν) :
    Integrable (fun x => x * (k x t + γ * radial t x)) ν ∧
    0 ≤ ∫ x, x * (k x t + γ * radial t x) ∂ν := by
  have ha : IntegralEq ν (fun x => x * k x t) (∫ x, x * k x t ∂ν) := ⟨hk.1, rfl⟩
  have h := (ha.add (hr.scale γ)).congr (g := fun x => x * (k x t + γ * radial t x))
    (by intro; ring)
  exact ⟨h.1, by rw [h.2, mul_zero, add_zero]; exact hk.2⟩

private lemma local_stability (repr : SpectralRepresentation) (axes : AxisAndDepthDerivatives) :
    LocalStability := by
  intro s l hsl hker V hV Ω _ t ht hi hm
  obtain ⟨ν, hν⟩ := repr V hV
  obtain ⟨γ, _, h₀, h₁, h₂, h₃⟩ := hker
  have hr := diag_min hν axes ht hi hm
  have hk := split_min hν ht hi hm
  have hc := combine (γ := γ) hr hk
  constructor
  · by_contra! hst
    rcases le_or_gt t (185/1000) with h | h
    · exact strict_absurd hν hc.1 hc.2 (h₁ _ ⟨hst,h⟩)
    rcases le_or_gt t (262/1000) with h' | h'
    · have hc' := combine (γ := 1) hr hk
      exact strict_absurd hν hc'.1 hc'.2 (by simpa only [one_mul] using h₂ _ ⟨h.le,h'⟩)
    exact strict_absurd hν hr.1 hr.2.ge (h₃ _ ⟨h'.le,ht.2.le⟩)
  · rintro rfl
    refine two_atoms hν (lt_of_lt_of_le (by norm_num) hsl.2.1.1) ?_
    filter_upwards [spectral_nonneg hν, vanishing hν hc.1 hc.2 (fun x hx => (h₀ x hx).1)]
      with x hx hz
    rcases hx.eq_or_lt with h | h
    · exact .inl h.symm
    exact hz.imp_right (h₀ x h).2.mp

end A15.Local

/-- E1–E2. The soft exponent branch and the separating kernels give the upper
bound for a local square minimum and force a single positive atom at equality. -/
theorem a15 : a15Spec := fun repr axes n08 =>
  ⟨A15.stability_theory n08, A15.Local.local_stability repr axes⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain

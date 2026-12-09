import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain Set Filter
open scoped Topology

noncomputable section
namespace A09

/-! We work with the logarithmic derivative in the original depth coordinate.
If D = x d/dx, then g = D log h and -Dg = curvature. The formula below
makes strict increase of the curvature explicit, without a series expansion. -/

def q (l x : ℝ) := 2 * x * Real.exp (l * (2 * x^2 + x - 1))
def poly (l x : ℝ) := 1 + l * x + 4 * l * x^2
def g (l x : ℝ) := 1 - l * x - q l x * poly l x / (1 - q l x)
def curvature (l x : ℝ) :=
  l * x + q l x * poly l x ^ 2 / (1 - q l x)^2 +
    q l x * (l * x + 8 * l * x^2) / (1 - q l x)

variable {l c a r u x y b : ℝ}

theorem h_zero (l : ℝ) : h l 0 = 0 := by simp [h]

theorem h_half (l : ℝ) : h l (1/2) = 0 := by
  unfold h
  norm_num

theorem q_bounds (hl : 0 < l) (hx : x ∈ Ioo 0 (1/2)) :
    0 < q l x ∧ q l x < 1 := by
  obtain ⟨hx, hx'⟩ := hx
  unfold q
  refine ⟨by positivity, ?_⟩
  have hex : Real.exp (l * (2 * x^2 + x - 1)) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg hl (by nlinarith)
  exact (mul_lt_mul_of_pos_left hex (by positivity : 0 < 2*x)).trans (by linarith)

theorem h_factor (l x : ℝ) :
    h l x = x * Real.exp (l * -x) * (1 - q l x) := by
  have he : Real.exp (l * (2 * x ^ 2 - 1)) =
      Real.exp (l * -x) * Real.exp (l * (2 * x ^ 2 + x - 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold h gaussian q
  rw [he]
  ring

theorem h_pos (hl : 0 < l) (hx : x ∈ Ioo 0 (1/2)) : 0 < h l x := by
  rw [h_factor]
  exact mul_pos (mul_pos hx.1 (Real.exp_pos _)) (sub_pos.mpr (q_bounds hl hx).2)

theorem h_deriv (l x : ℝ) : HasDerivAt (h l) (-k l x) x := by
  have hd := hasDerivAt_id' x
  unfold h k gaussian
  convert (hd.mul (hd.neg.const_mul l).exp).sub
    (((hd.pow 2).const_mul 2).mul ((((hd.pow 2).const_mul 2).sub_const 1).const_mul l).exp)
    using 1
  simp only [Pi.pow_apply, Pi.neg_apply]
  ring

theorem h_cont (l : ℝ) : Continuous (h l) :=
  continuous_iff_continuousAt.mpr fun x => (h_deriv l x).continuousAt

theorem poly_deriv (l x : ℝ) :
    HasDerivAt (poly l) (l + 8 * l * x) x := by
  have hd := hasDerivAt_id' x
  unfold poly
  convert ((hd.const_mul l).const_add 1).add ((hd.pow 2).const_mul (4 * l)) using 1
  ring

theorem q_deriv (l : ℝ) (hx : 0 < x) :
    HasDerivAt (q l) (q l x * poly l x / x) x := by
  have hd := hasDerivAt_id' x
  unfold q poly
  convert (hd.const_mul 2).mul
    (((((hd.pow 2).const_mul 2).add hd).sub_const 1).const_mul l).exp using 1
  simp only [Pi.pow_apply, Pi.add_apply]
  field_simp
  ring

theorem g_deriv (hl : 0 < l) (hx : x ∈ Ioo 0 (1/2)) :
    HasDerivAt (g l) (-(curvature l x) / x) x := by
  have hx₀ := hx.1
  have hq := q_deriv l hx₀
  have hd := sub_pos.mpr (q_bounds hl hx).2
  unfold g curvature
  convert (((hasDerivAt_id' x).const_mul l).const_sub 1).sub
    ((hq.mul (poly_deriv l x)).div (hq.const_sub 1) hd.ne') using 1
  simp only [Pi.mul_apply]
  field_simp
  unfold poly
  ring

theorem h_log_deriv (hl : 0 < l) (hx : x ∈ Ioo 0 (1/2)) :
    x * deriv (h l) x = h l x * g l x := by
  have hx₀ := hx.1
  have hd := sub_pos.mpr (q_bounds hl hx).2
  have he := (((hasDerivAt_id' x).mul ((hasDerivAt_id' x).neg.const_mul l).exp).mul
    ((q_deriv l hx₀).const_sub 1))
  rw [show h l = fun y => y * Real.exp (l * -y) * (1 - q l y) from funext (h_factor l)]
  have hh : HasDerivAt (fun y => y * Real.exp (l * -y) * (1 - q l y))
      ((1 * Real.exp (l * -x) + x * (Real.exp (l * -x) * (l * -1))) * (1 - q l x) +
        x * Real.exp (l * -x) * -(q l x * poly l x / x)) x := he
  rw [hh.deriv]
  unfold g
  field_simp
  ring

theorem curvature_pos (hl : 0 < l) (hx : x ∈ Ioo 0 (1/2)) : 0 < curvature l x := by
  obtain ⟨h₁,h₂⟩ := q_bounds hl hx
  have hx₀ := hx.1
  have hd := sub_pos.mpr h₂
  unfold curvature
  positivity

theorem curvature_strictMono (hl : 0 < l) :
    StrictMonoOn (curvature l) (Ioo 0 (1/2)) := by
  intro x hx y hy hxy
  have hx₀ := hx.1
  have hy₀ := hy.1
  obtain ⟨hqx, hqx'⟩ := q_bounds hl hx
  obtain ⟨hqy, hqy'⟩ := q_bounds hl hy
  have hqx₀ := sub_pos.mpr hqx'
  have hqy₀ := sub_pos.mpr hqy'
  have hq : q l x < q l y := by
    unfold q
    gcongr
  unfold curvature poly
  gcongr

theorem g_strictAnti (hl : 0 < l) : StrictAntiOn (g l) (Ioo 0 (1/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro x hx
    exact (g_deriv hl hx).continuousAt.continuousWithinAt
  intro x hx
  have ht := interior_subset hx
  rw [(g_deriv hl ht).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (curvature_pos hl ht)) ht.1

/-- Work on both closed monotonicity intervals, so the inverse on the left
branch extends continuously to the two endpoint values. -/
structure Peak (l c : ℝ) : Prop where
  pos : 0 < l
  mem : c ∈ Ioo 0 (1/2)
  zero : g l c = 0

theorem k_iff (hl : 0 < l) (hx : x ∈ Ioo 0 (1/2)) :
    k l x = 0 ↔ g l x = 0 := by
  have hm := h_log_deriv hl hx
  rw [(h_deriv l x).deriv] at hm
  have he : x * -k l x = 0 ↔ h l x * g l x = 0 := by rw [hm]
  simpa only [mul_eq_zero, hx.1.ne', (h_pos hl hx).ne', false_or, neg_eq_zero] using he

theorem exists_peak (hl : 0 < l) : ∃ c, Peak l c := by
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_zero (by norm_num : (0 : ℝ) < 1/2)
    (h_cont l).continuousOn ((h_zero l).trans (h_half l).symm)
  rw [(h_deriv l c).deriv, neg_eq_zero] at he
  exact ⟨c, hl, hc, (k_iff hl hc).mp he⟩

theorem Peak.k_zero (hc : Peak l c) (hx : x ∈ Ioo 0 (1/2)) :
    k l x = 0 ↔ x = c := by
  rw [k_iff hc.pos hx, ← hc.zero]
  exact (g_strictAnti hc.pos).injOn.eq_iff hx hc.mem

theorem Peak.left_pos (hc : Peak l c) (hx : x ∈ Ioo 0 c) : 0 < deriv (h l) x := by
  have hm : x ∈ Ioo 0 (1/2) := ⟨hx.1, hx.2.trans hc.mem.2⟩
  have hg := g_strictAnti hc.pos hm hc.mem hx.2
  rw [hc.zero] at hg
  have hd := mul_pos (h_pos hc.pos hm) hg
  rw [← h_log_deriv hc.pos hm] at hd
  exact pos_of_mul_pos_right hd hx.1.le

theorem Peak.right_neg (hc : Peak l c) (hx : x ∈ Ioo c (1/2)) :
    deriv (h l) x < 0 := by
  have hm : x ∈ Ioo 0 (1/2) := ⟨hc.mem.1.trans hx.1, hx.2⟩
  have hg := g_strictAnti hc.pos hc.mem hm hx.1
  rw [hc.zero] at hg
  have hd := mul_neg_of_pos_of_neg (h_pos hc.pos hm) hg
  rw [← h_log_deriv hc.pos hm] at hd
  exact neg_of_mul_neg_right hd hm.1.le

theorem Peak.left_mono (hc : Peak l c) : StrictMonoOn (h l) (Icc 0 c) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (h_cont _).continuousOn
  rw [interior_Icc]
  exact fun _ hx => hc.left_pos hx

theorem Peak.right_anti (hc : Peak l c) : StrictAntiOn (h l) (Icc c (1/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (h_cont _).continuousOn
  rw [interior_Icc]
  exact fun _ hx => hc.right_neg hx

theorem Peak.straddle (hc : Peak l c) (hx : 0 < x) (hxy : x < y) (hy : y < 1/2)
    (heq : h l x = h l y) : x < c ∧ c < y := by
  constructor
  · by_contra! hcx
    exact (hc.right_anti ⟨hcx, (hxy.trans hy).le⟩ ⟨hcx.trans hxy.le, hy.le⟩ hxy).ne heq.symm
  · by_contra! hyc
    exact (hc.left_mono ⟨hx.le, hxy.le.trans hyc⟩ ⟨(hx.trans hxy).le, hyc⟩ hxy).ne heq

/-! On a fiber of product r², the logarithmic gap F(x) starts at zero
when x = r. Its derivative is S(x)/x, where S is strictly increasing.
Thus any second zero has positive derivative and separates the signs. -/

def logGap (l r x : ℝ) := Real.log (h l (r^2/x)) - Real.log (h l x)
def gapSlope (l r x : ℝ) := -g l (r^2/x) - g l x

theorem div_deriv (u : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => u/y) (-(u/x) / x) x := by
  convert (hasDerivAt_const x u).div (hasDerivAt_id' x) hx.ne' using 1
  field_simp
  ring

theorem first_mem (hr : 0 < r) (hx : x ∈ Ico r (1/2)) :
    r^2/x ∈ Ioo 0 (1/2) := by
  have hx₀ := hr.trans_le hx.1
  refine ⟨by positivity, lt_of_le_of_lt ?_ hx.2⟩
  rw [div_le_iff₀ hx₀, ← sq]
  exact pow_le_pow_left₀ hr.le hx.1 2

theorem logh_deriv (hl : 0 < l) (hx : x ∈ Ioo 0 (1/2)) :
    HasDerivAt (fun y => Real.log (h l y)) (g l x / x) x := by
  have hh := h_pos hl hx
  have he := h_log_deriv hl hx
  have hd : HasDerivAt (h l) (deriv (h l) x) x := (h_deriv l x).differentiableAt.hasDerivAt
  convert hd.log hh.ne' using 1
  rw [div_eq_div_iff hx.1.ne' hh.ne']
  linear_combination -he

theorem logGap_deriv (hl : 0 < l) (hr : 0 < r) (hx : x ∈ Ico r (1/2)) :
    HasDerivAt (logGap l r) (gapSlope l r x / x) x := by
  have hx₀ := hr.trans_le hx.1
  have ha := first_mem hr hx
  have ha₀ := ha.1
  have hd := (logh_deriv hl ha).comp x (div_deriv (r^2) hx₀)
  unfold logGap gapSlope
  convert hd.sub (logh_deriv hl ⟨hx₀, hx.2⟩) using 1
  · rfl
  field_simp

theorem gapSlope_deriv (hl : 0 < l) (hr : 0 < r) (hx : x ∈ Ico r (1/2)) :
    HasDerivAt (gapSlope l r) ((curvature l x - curvature l (r^2/x)) / x) x := by
  have hx₀ := hr.trans_le hx.1
  have ha := first_mem hr hx
  have ha₀ := ha.1
  have hd := (g_deriv hl ha).comp x (div_deriv (r^2) hx₀)
  unfold gapSlope
  convert hd.neg.sub (g_deriv hl ⟨hx₀, hx.2⟩) using 1
  · rfl
  field_simp
  ring

theorem slope_mono (hl : 0 < l) (hr : 0 < r) :
    StrictMonoOn (gapSlope l r) (Ico r (1/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · exact fun _ hx => (gapSlope_deriv hl hr hx).continuousAt.continuousWithinAt
  rw [interior_Ico]
  intro x hx
  have hx₀ := hr.trans hx.1
  have hm : x ∈ Ico r (1/2) := ⟨hx.1.le, hx.2⟩
  rw [(gapSlope_deriv hl hr hm).deriv]
  refine div_pos (sub_pos.mpr (curvature_strictMono hl (first_mem hr hm) ⟨hx₀, hx.2⟩ ?_)) hx₀
  rw [div_lt_iff₀ hx₀, ← sq]
  exact (sq_lt_sq₀ hr.le hx₀.le).mpr hx.1

theorem logGap_cont (hl : 0 < l) (hr : 0 < r) : ContinuousOn (logGap l r) (Ico r (1/2)) :=
  fun _ hx => (logGap_deriv hl hr hx).continuousAt.continuousWithinAt

theorem div_self_sq (hr : 0 < r) : r^2/r = r := by
  rw [sq, mul_div_cancel_right₀ _ hr.ne']

theorem logGap_start (l : ℝ) (hr : 0 < r) : logGap l r r = 0 := by
  rw [logGap, div_self_sq hr, sub_self]

theorem logGap_increasing (hl : 0 < l) (hr : 0 < r) (hy : y ∈ Ico r (1/2))
    (hs : 0 ≤ gapSlope l r y) : StrictMonoOn (logGap l r) (Ico y (1/2)) := by
  have hsub := Ico_subset_Ico hy.1 (le_refl (1/2 : ℝ))
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _) ((logGap_cont hl hr).mono hsub)
  rw [interior_Ico]
  intro x hx
  have hm := hsub (show x ∈ Ico y (1/2) from ⟨hx.1.le, hx.2⟩)
  rw [(logGap_deriv hl hr hm).deriv]
  exact div_pos (hs.trans_lt (slope_mono hl hr hy hm hx.1)) (hr.trans_le hm.1)

theorem square_sign (hc : Peak l c) (hr : c ≤ r) (hx : x ∈ Ioo r (1/2)) :
    h l x < h l (r^2/x) := by
  have hr₀ := hc.mem.1.trans_le hr
  have hr' := hx.1.trans hx.2
  have hrr : r ∈ Ico r (1/2) := ⟨le_rfl, hr'⟩
  have hxx : x ∈ Ico r (1/2) := ⟨hx.1.le, hx.2⟩
  have hg := (g_strictAnti hc.pos).antitoneOn hc.mem ⟨hr₀, hr'⟩ hr
  have hs : 0 ≤ gapSlope l r r := by
    rw [gapSlope, div_self_sq hr₀]
    rw [hc.zero] at hg
    linarith
  have he := logGap_increasing hc.pos hr₀ hrr hs hrr hxx hx.1
  rw [logGap_start _ hr₀, logGap, sub_pos] at he
  exact (Real.log_lt_log_iff (h_pos hc.pos ⟨hr₀.trans hx.1, hx.2⟩)
    (h_pos hc.pos (first_mem hr₀ hxx))).mp he

theorem root_signs (hl : 0 < l) (hr : 0 < r) (hb : b ∈ Ioo r (1/2))
    (he : h l (r^2/b) = h l b) :
    0 < gapSlope l r b ∧
    (∀ x ∈ Ioo r b, h l (r^2/x) < h l x) ∧
    (∀ x ∈ Ioo b (1/2), h l x < h l (r^2/x)) := by
  have hb' : b ∈ Ico r (1/2) := ⟨hb.1.le, hb.2⟩
  have hsub : Icc r b ⊆ Ico r (1/2) := fun _ hx => ⟨hx.1, hx.2.trans_lt hb.2⟩
  have hb₀ : logGap l r b = 0 := by rw [logGap, he, sub_self]
  obtain ⟨t, ht, ht₀⟩ := exists_deriv_eq_zero hb.1 ((logGap_cont hl hr).mono hsub)
    ((logGap_start l hr).trans hb₀.symm)
  have ht' := hsub (Ioo_subset_Icc_self ht)
  rw [(logGap_deriv hl hr ht').deriv, div_eq_zero_iff] at ht₀
  have hs := ht₀.resolve_right (hr.trans ht.1).ne'
  have hinc := logGap_increasing hl hr ht' hs.ge
  have hdec : StrictAntiOn (logGap l r) (Icc r t) := by
    have hi : Icc r t ⊆ Ico r (1/2) :=
      fun _ hx => ⟨hx.1, hx.2.trans_lt ht'.2⟩
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ((logGap_cont hl hr).mono hi)
    rw [interior_Icc]
    intro x hx
    have hxm := hi (Ioo_subset_Icc_self hx)
    rw [(logGap_deriv hl hr hxm).deriv]
    exact div_neg_of_neg_of_pos ((slope_mono hl hr hxm ht' hx.2).trans_eq hs) (hr.trans hx.1)
  refine ⟨hs ▸ slope_mono hl hr ht' hb' ht.2, ?_, ?_⟩
  · intro x hx
    have hx' := hsub (Ioo_subset_Icc_self hx)
    have hgap : logGap l r x < 0 := by
      rcases le_total x t with hxt | htx
      · exact (hdec ⟨le_rfl, ht.1.le⟩ ⟨hx.1.le, hxt⟩ hx.1).trans_eq (logGap_start _ hr)
      exact (hinc ⟨htx, hx'.2⟩ ⟨ht.2.le, hb.2⟩ hx.2).trans_eq hb₀
    rw [logGap, sub_neg] at hgap
    exact (Real.log_lt_log_iff (h_pos hl (first_mem hr hx'))
      (h_pos hl ⟨hr.trans hx.1, hx'.2⟩)).mp hgap
  · intro x hx
    have hx' : x ∈ Ico r (1/2) := ⟨(hb.1.trans hx.1).le, hx.2⟩
    have hgap := hinc ⟨ht.2.le, hb.2⟩ ⟨(ht.2.trans hx.1).le, hx.2⟩ hx.1
    rw [hb₀, logGap, sub_pos] at hgap
    exact (Real.log_lt_log_iff (h_pos hl ⟨hr.trans_le hx'.1, hx.2⟩)
      (h_pos hl (first_mem hr hx'))).mp hgap

/-! The four cross terms are constant on each fiber. The two remaining
one-variable terms give both the energy derivative and the strict curvature
at a non-diagonal stationary point. -/

def single (l x : ℝ) := 2 * gaussian l (-x) + gaussian l (2 * x^2 - 1)
def velocity (l u x : ℝ) := 2 * l * (h l (u/x) - h l x) / x

theorem energy_split (l a b : ℝ) :
    familyEnergy (gaussian l) (a,b) = single l a + single l b + 4 * gaussian l (a*b) := by
  unfold familyEnergy Foundation.depthEnergy single
  dsimp
  ring

theorem single_deriv (l : ℝ) (hx : 0 < x) :
    HasDerivAt (single l) (-(2*l) * h l x / x) x := by
  have hd := hasDerivAt_id' x
  unfold single h gaussian
  convert (((hd.neg.const_mul l).exp).const_mul 2).add
    ((((hd.pow 2).const_mul 2).sub_const 1).const_mul l).exp using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  field_simp
  ring

theorem product_deriv (l : ℝ) (hu : 0 < u) (hx : 0 < x) :
    HasDerivAt (productEnergy l u) (velocity l u x) x := by
  have hd := (((single_deriv l (div_pos hu hx)).comp x (div_deriv u hx)).add
    (single_deriv l hx)).add_const (4 * gaussian l u)
  apply HasDerivAt.congr_of_eventuallyEq (f := fun y =>
    single l (u/y) + single l y + 4 * gaussian l u)
  · unfold velocity
    convert hd using 1
    · rfl
    field_simp
    ring
  filter_upwards [lt_mem_nhds hx] with y hy
  change familyEnergy (gaussian l) (u/y,y) = _
  rw [energy_split, div_mul_cancel₀ _ hy.ne']

theorem h_scaled_deriv (hl : 0 < l) (hx : x ∈ Ioo 0 (1/2)) :
    HasDerivAt (h l) (h l x * g l x / x) x := by
  rw [← h_log_deriv hl hx, mul_div_cancel_left₀ _ hx.1.ne']
  exact (h_deriv l x).differentiableAt.hasDerivAt

theorem product_second_pos (hl : 0 < l) (hr : 0 < r) (hb : b ∈ Ioo r (1/2))
    (he : h l (r^2/b) = h l b) (hs : 0 < gapSlope l r b) :
    0 < deriv (deriv (productEnergy l (r^2))) b := by
  have hb₀ := hr.trans hb.1
  have ha := first_mem hr (show b ∈ Ico r (1/2) from ⟨hb.1.le,hb.2⟩)
  have ha₀ := ha.1
  have hb' : b ∈ Ioo 0 (1/2) := ⟨hb₀, hb.2⟩
  have hd₁ := (h_scaled_deriv hl ha).comp b (div_deriv (r^2) hb₀)
  have hd := (((hd₁.sub (h_scaled_deriv hl hb')).const_mul (2*l)).div
    (hasDerivAt_id' b) hb₀.ne')
  have hd' : HasDerivAt (velocity l (r^2)) (2 * l * h l b * gapSlope l r b / b^2) b := by
    unfold velocity gapSlope
    convert hd using 1
    · rfl
    simp only [Pi.sub_apply, Function.comp_apply, he, sub_self, mul_zero]
    field_simp
    ring
  have hv : deriv (productEnergy l (r^2)) =ᶠ[𝓝 b] velocity l (r^2) := by
    filter_upwards [lt_mem_nhds hb₀] with x hx
    exact (product_deriv l (pow_pos hr 2) hx).deriv
  rw [hv.deriv_eq, hd'.deriv]
  have hp := h_pos hl hb'
  positivity

theorem unique_of_strict {p : Param} (hp : p ∈ fiber u)
    (hs : ∀ q ∈ fiber u, q ≠ p → familyEnergy (gaussian l) p < familyEnergy (gaussian l) q) :
    uniqueMinOn (gaussian l) (fiber u) p := by
  intro q
  constructor
  · intro hm
    exact by_contra fun hn => (hs q hm.1 hn).not_ge (hm.2 _ hp)
  rintro rfl
  refine ⟨hp, fun x hx => ?_⟩
  rcases eq_or_ne x q with rfl | hn
  · exact le_rfl
  exact (hs _ hx hn).le

theorem zero_fiber (hl : 0 < l) : uniqueMinOn (gaussian l) (fiber 0) endpoint := by
  have hd : StrictAntiOn (single l) (Icc 0 (1/2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · unfold single gaussian
      fun_prop
    rw [interior_Icc]
    intro x hx
    rw [(single_deriv l hx.1).deriv]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (h_pos hl hx)) hx.1
  apply unique_of_strict
  · exact ⟨⟨le_rfl, by norm_num [endpoint], le_rfl⟩, by simp [z, endpoint]⟩
  rintro ⟨a,b⟩ ⟨⟨ha, hab, hb⟩, he⟩ hn
  change 0 ≤ a at ha
  change a ≤ b at hab
  change b ≤ 1/2 at hb
  change a*b = 0 at he
  have ha₀ : a = 0 := (mul_eq_zero.mp he).elim id (fun h => le_antisymm (hab.trans_eq h) ha)
  subst a
  have hb' : b < 1/2 := lt_of_le_of_ne hb fun e => hn (Prod.ext rfl e)
  unfold endpoint
  rw [energy_split, energy_split, zero_mul, zero_mul]
  exact add_lt_add_left (add_lt_add_right (hd ⟨hab,hb⟩ ⟨by norm_num,le_rfl⟩ hb') _) _

theorem product_cont (l u : ℝ) (hr : 0 < r) (y : ℝ) :
    ContinuousOn (productEnergy l u) (Icc r y) := by
  have hn : ∀ t ∈ Icc r y, t ≠ 0 := fun t ht => (hr.trans_le ht.1).ne'
  unfold productEnergy energyAt familyEnergy Foundation.depthEnergy gaussian
  dsimp
  fun_prop (disch := exact hn _ ‹_›)

theorem product_min (hl : 0 < l) (hr : 0 < r) (hb : b ∈ Icc r (1/2))
    (hdec : ∀ x ∈ Ioo r b, h l (r^2/x) < h l x)
    (hinc : ∀ x ∈ Ioo b (1/2), h l x < h l (r^2/x)) :
    uniqueMinOn (gaussian l) (fiber (r^2)) (r^2/b,b) := by
  have hb₀ := hr.trans_le hb.1
  have hanti : StrictAntiOn (productEnergy l (r^2)) (Icc r b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (product_cont _ _ hr _)
    rw [interior_Icc]
    intro x hx
    have hx₀ := hr.trans hx.1
    rw [(product_deriv l (pow_pos hr 2) hx₀).deriv, velocity]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (hdec x hx))) hx₀
  have hmono : StrictMonoOn (productEnergy l (r^2)) (Icc b (1/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (product_cont _ _ hb₀ _)
    rw [interior_Icc]
    intro x hx
    have hx₀ := hb₀.trans hx.1
    rw [(product_deriv l (pow_pos hr 2) hx₀).deriv, velocity]
    exact div_pos (mul_pos (by positivity) (sub_pos.mpr (hinc x hx))) hx₀
  have hb₁ : r^2/b ≤ b := by
    rw [div_le_iff₀ hb₀, ← sq]
    exact pow_le_pow_left₀ hr.le hb.1 2
  apply unique_of_strict
  · exact ⟨⟨div_nonneg (sq_nonneg _) hb₀.le, hb₁, hb.2⟩, div_mul_cancel₀ _ hb₀.ne'⟩
  rintro ⟨x,y⟩ ⟨⟨h₀, hxy, hy⟩, he⟩ hn
  change 0 ≤ x at h₀
  change x ≤ y at hxy
  change y ≤ 1/2 at hy
  change x*y = r^2 at he
  have hy₀ := h₀.trans hxy
  have hry : r ≤ y := by
    rw [← sq_le_sq₀ hr.le hy₀, ← he, sq]
    exact mul_le_mul_of_nonneg_right hxy hy₀
  have he' := (eq_div_iff (hr.trans_le hry).ne').mpr he
  subst x
  change productEnergy l (r^2) b < productEnergy l (r^2) y
  rcases lt_trichotomy y b with hyb | rfl | hby
  · exact hanti ⟨hry, hyb.le⟩ ⟨hb.1, le_rfl⟩ hyb
  · exact False.elim (hn rfl)
  · exact hmono ⟨le_rfl,hb.2⟩ ⟨hby.le,hy⟩ hby

theorem square_min (hc : Peak l c) (hu : u ∈ Icc (c^2) (1/4)) :
    uniqueMinOn (gaussian l) (fiber u) (square (Real.sqrt u)) := by
  have hu₀ := (sq_nonneg c).trans hu.1
  have hr := Real.le_sqrt_of_sq_le hu.1
  have hr₀ := hc.mem.1.trans_le hr
  have hr' : Real.sqrt u ≤ 1/2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · linarith [hu.2]
  have hm := product_min hc.pos hr₀ ⟨le_rfl,hr'⟩
    (fun x hx => False.elim (lt_irrefl _ (hx.1.trans hx.2))) (fun x hx => square_sign hc hr hx)
  rw [div_self_sq hr₀, Real.sq_sqrt hu₀] at hm
  exact hm

theorem root_data (hl : 0 < l) (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (he : h l a = h l b) :
    uniqueMinOn (gaussian l) (fiber (a*b)) (a,b) ∧
    0 < deriv (deriv (productEnergy l (a*b))) b ∧
    ∀ x ∈ Ioo b (1/2), h l x < h l (a*b/x) := by
  have hb₀ := ha.trans hab
  have hu := mul_pos ha hb₀
  have hr := Real.sqrt_pos_of_pos hu
  have hrb : Real.sqrt (a*b) < b := by
    rw [Real.sqrt_lt' hb₀, sq]
    exact mul_lt_mul_of_pos_right hab hb₀
  have hb' : b ∈ Ioo (Real.sqrt (a*b)) (1/2) := ⟨hrb,hb⟩
  have he' : h l ((Real.sqrt (a*b))^2/b) = h l b := by
    rw [Real.sq_sqrt hu.le, mul_div_cancel_right₀ _ hb₀.ne', he]
  obtain ⟨hs, hdec, hinc⟩ := root_signs hl hr hb' he'
  have hm := product_min hl hr (Ioo_subset_Icc_self hb') hdec hinc
  have hd := product_second_pos hl hr hb' he' hs
  rw [Real.sq_sqrt hu.le, mul_div_cancel_right₀ _ hb₀.ne'] at hm
  rw [Real.sq_sqrt hu.le] at hd hinc
  exact ⟨hm, hd, hinc⟩

/-! A closed-interval inverse supplies continuity and both endpoint limits.
To order the products, evaluate the sign after the root on the first fiber
at the second right-hand depth and compare on the increasing branch. -/

theorem branch (hc : Peak l c) :
    ∃ a : ℝ → ℝ, ContinuousOn a (Icc c (1/2)) ∧
      (∀ b ∈ Icc c (1/2), a b ∈ Icc 0 c ∧ h l (a b) = h l b) := by
  have hpre : ∀ b : ℝ, ∃ t : Icc (0 : ℝ) c, b ∈ Icc c (1/2) → h l t = h l b := by
    intro b
    by_cases hb : b ∈ Icc c (1/2)
    · have hlo := hc.right_anti.antitoneOn hb ⟨hc.mem.2.le, le_rfl⟩ hb.2
      have hup := hc.right_anti.antitoneOn ⟨le_rfl, hc.mem.2.le⟩ hb hb.1
      rw [h_half] at hlo
      obtain ⟨x, hx, he⟩ := intermediate_value_Icc hc.mem.1.le (h_cont l).continuousOn
        (show h l b ∈ Icc (h l 0) (h l c) from ⟨by rwa [h_zero], hup⟩)
      exact ⟨⟨x,hx⟩, fun _ => he⟩
    exact ⟨⟨0, le_rfl, hc.mem.1.le⟩, fun hh => False.elim (hb hh)⟩
  choose v hv using hpre
  have hf : Continuous ((Icc (0 : ℝ) c).domRestrict (h l)) :=
    continuousOn_iff_continuous_domRestrict.mp (h_cont _).continuousOn
  have hE := hf.isClosedEmbedding hc.left_mono.injOn.injective
  have hcont : ContinuousOn v (Icc c (1/2)) := by
    rw [hE.isInducing.continuousOn_iff]
    exact (h_cont l).continuousOn.congr (fun b hb => hv b hb)
  exact ⟨fun b => (v b).val, continuous_subtype_val.comp_continuousOn hcont,
    fun b hb => ⟨(v b).property, hv b hb⟩⟩

theorem shape : GaussianShape := by
  intro l hl
  obtain ⟨c,hc⟩ := exists_peak hl
  refine ⟨c, hc.mem, (hc.k_zero hc.mem).mpr rfl, hc.left_mono.mono Ioo_subset_Icc_self,
    hc.right_anti.mono Ioo_subset_Icc_self, fun _ hx => hc.k_zero hx, zero_fiber hl,
    fun _ hu => square_min hc hu, ?_⟩
  obtain ⟨a, ha, he⟩ := branch hc
  have hleft : c ∈ Icc c (1/2) := ⟨le_rfl, hc.mem.2.le⟩
  have hright : (1/2 : ℝ) ∈ Icc c (1/2) := ⟨hc.mem.2.le, le_rfl⟩
  have hac : a c = c :=
    hc.left_mono.injOn (he _ hleft).1 ⟨hc.mem.1.le,le_rfl⟩ (he _ hleft).2
  have ha₀ : a (1/2) = 0 := by
    apply hc.left_mono.injOn (he _ hright).1 ⟨le_rfl,hc.mem.1.le⟩
    rw [(he _ hright).2, h_half, h_zero]
  have hanti : StrictAntiOn a (Icc c (1/2)) := by
    intro x hx y hy hxy
    apply (hc.left_mono.lt_iff_lt (he _ hy).1 (he _ hx).1).mp
    rw [(he _ hx).2, (he _ hy).2]
    exact hc.right_anti hx hy hxy
  have hi : ∀ b ∈ Ioo c (1/2), a b ∈ Ioo 0 c := by
    intro b hb
    have hb' := Ioo_subset_Icc_self hb
    exact ⟨ha₀ ▸ hanti hb' hright hb.2, (hanti hleft hb' hb.1).trans_eq hac⟩
  have hp : ContinuousOn (fun x => a x*x) (Icc c (1/2)) := ha.mul continuousOn_id
  refine ⟨a, ha.mono Ioo_subset_Icc_self, hanti.mono Ioo_subset_Icc_self, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hax := hi x hx
    have hay := hi y hy
    have hy₀ := hc.mem.1.trans hy.1
    have hx₀ := hc.mem.1.trans hx.1
    have hs := (root_data hl hax.1 (hax.2.trans hx.1) hx.2
      (he x (Ioo_subset_Icc_self hx)).2).2.2 y ⟨hxy,hy.2⟩
    rw [← (he y (Ioo_subset_Icc_self hy)).2] at hs
    have hlt : a x*x/y < a x := by
      rw [div_lt_iff₀ hy₀]
      exact mul_lt_mul_of_pos_left hxy hax.1
    have hmem : a x*x/y ∈ Icc 0 c :=
      ⟨(div_pos (mul_pos hax.1 hx₀) hy₀).le, (hlt.trans hax.2).le⟩
    exact (lt_div_iff₀ hy₀).mp ((hc.left_mono.lt_iff_lt (Ioo_subset_Icc_self hay) hmem).mp hs)
  · have ht := (ha _ hright).tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hc.mem.2))
    rwa [ha₀] at ht
  · have ht := (hp _ hleft).tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hc.mem.2))
    simpa only [hac, sq] using ht
  · intro b hb
    have hab := hi b hb
    have heq := (he b (Ioo_subset_Icc_self hb)).2
    have hm := root_data hl hab.1 (hab.2.trans hb.1) hb.2 heq
    exact ⟨hab.1, hab.2, heq, hm.1, hc.left_pos hab, hc.right_neg hb, hm.2.1⟩
  · intro u hu
    apply intermediate_value_Ioo' hc.mem.2.le hp
    simpa only [ha₀, hac, zero_mul, sq] using hu

end A09

namespace SoftZeros

private lemma factor_h (r x : ℝ) :
    h r x = x * Real.exp (r * (2 * x^2 - 1)) *
      (Real.exp (r * ((1 - 2*x) * (1+x))) - 2*x) := by
  unfold h gaussian
  rw [mul_sub (x * Real.exp _) _ (2*x), mul_assoc x (Real.exp _) (Real.exp _), ← Real.exp_add,
    show r * (2*x^2 - 1) + r * ((1 - 2*x)*(1+x)) = r * (-x) by ring]
  ring

/-- At the negative zero of the second term, the first one is positive.
The strict inequality is the secant inequality for log at 2a, 2b and 1. -/
private lemma negative_sample {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1/2) :
    ∃ r : ℝ, r < 0 ∧ 0 < h r a - h r b := by
  have hb0 := ha.trans hab
  have xa : 2*a < 1 := by linarith
  have xb : 2*b < 1 := by linarith
  have hl := Real.log_neg (by positivity : 0 < 2*b) xb
  let r := Real.log (2*b) / ((1-2*b)*(1+b))
  have hden : 0 < (1-2*b)*(1+b) := mul_pos (by linarith) (by positivity)
  have hr : r < 0 := div_neg_of_neg_of_pos hl hden
  have hrb : r * ((1-2*b)*(1+b)) = Real.log (2*b) := div_mul_cancel₀ _ hden.ne'
  have hsec := strictConcaveOn_log_Ioi.secant_strict_mono (show (1:ℝ) ∈ Ioi 0 from mem_Ioi.mpr zero_lt_one)
    (show 2*a ∈ Ioi (0:ℝ) from by simp only [mem_Ioi]; positivity)
    (show 2*b ∈ Ioi (0:ℝ) from by simp only [mem_Ioi]; positivity) xa.ne xb.ne (by linarith)
  rw [Real.log_one, sub_zero, sub_zero, ← neg_div_neg_eq, ← neg_div_neg_eq (Real.log (2*a)),
    neg_sub, neg_sub, div_lt_div_iff₀ (by linarith) (by linarith)] at hsec
  have h₁ : Real.log (2*a) < r * ((1-2*a)*(1+b)) := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ 1-2*b)
    rw [← hrb] at hsec
    linarith only [hsec]
  have h₂ : Real.log (2*a) < r * ((1-2*a)*(1+a)) :=
    h₁.trans (mul_lt_mul_of_neg_left (mul_lt_mul_of_pos_left (by linarith) (by linarith)) hr)
  refine ⟨r, hr, ?_⟩
  rw [factor_h, factor_h r b, hrb, Real.exp_log (by positivity), sub_self, mul_zero, sub_zero]
  exact mul_pos (mul_pos ha (Real.exp_pos _)) (sub_pos.mpr ((Real.log_lt_iff_lt_exp
    (by positivity : 0 < 2*a)).mp h₂))

private lemma tail_decay {c : ℝ} (hc : c < 0) :
    Tendsto (fun x : ℝ => Real.exp (c*x)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)

/-- Divide by the extreme exponential to read off the sign at each end. -/
private lemma outer_signs {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1/2) :
    (∀ᶠ x in atTop, h (-x) a - h (-x) b < 0) ∧
    (∀ᶠ x in atTop, 0 < h x a - h x b) := by
  let u := 2*a^2 - 1
  let v := 2*b^2 - 1
  have huv : u < v := by unfold u v; nlinarith
  have hvb : v < -b := by unfold v; nlinarith
  have hba : -b < -a := by linarith
  constructor
  · have hlim : Tendsto (fun x : ℝ =>
        a * Real.exp ((u+a)*x) - 2*a^2 -
        (b * Real.exp ((u+b)*x) - 2*b^2 * Real.exp ((u-v)*x))) atTop (𝓝 (-(2*a^2))) := by
      simpa only [mul_zero, sub_zero, zero_sub] using
        (((tail_decay (show u+a < 0 by linarith)).const_mul a).sub_const (2*a^2)).sub
          (((tail_decay (show u+b < 0 by linarith)).const_mul b).sub
            ((tail_decay (sub_neg.mpr huv)).const_mul (2*b^2)))
    filter_upwards [hlim.eventually (gt_mem_nhds (by nlinarith : -(2*a^2) < 0))] with x hx
    apply lt_of_mul_lt_mul_right _ (Real.exp_pos (u*x)).le
    change _ < (0:ℝ) at hx
    rw [zero_mul]
    convert hx using 1
    change (a * Real.exp (-x * -a) - 2*a^2 * Real.exp (-x * u) -
      (b * Real.exp (-x * -b) - 2*b^2 * Real.exp (-x * v))) * Real.exp (u*x) = _
    simp only [sub_mul, mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  · have hlim : Tendsto (fun x : ℝ =>
        a - 2*a^2 * Real.exp ((u+a)*x) -
        (b * Real.exp ((a-b)*x) - 2*b^2 * Real.exp ((v+a)*x))) atTop (𝓝 a) := by
      simpa only [mul_zero, sub_zero] using
        (((tail_decay (show u+a < 0 by linarith)).const_mul (2*a^2)).const_sub a).sub
          (((tail_decay (sub_neg.mpr hab)).const_mul b).sub
            ((tail_decay (show v+a < 0 by linarith)).const_mul (2*b^2)))
    filter_upwards [hlim.eventually (lt_mem_nhds ha)] with x hx
    apply lt_of_mul_lt_mul_right _ (Real.exp_pos (a*x)).le
    change 0 < _ at hx
    rw [zero_mul]
    convert hx using 1
    change (a * Real.exp (x * -a) - 2*a^2 * Real.exp (x * u) -
      (b * Real.exp (x * -b) - 2*b^2 * Real.exp (x * v))) * Real.exp (a*x) = _
    simp only [sub_mul, mul_assoc, ← Real.exp_add]
    ring_nf
    simp

/-- Saturate the bound of three simple zeros using the two negative zeros. -/
private lemma saturate {F : ℝ → ℝ} (hF : Continuous F)
    (hz : ∀ a b c, a < b → b < c → F a = 0 → F b = 0 → F c = 0 →
      (∀ y, F y = 0 → y = a ∨ y = b ∨ y = c) ∧
      deriv F a ≠ 0 ∧ deriv F b ≠ 0 ∧ deriv F c ≠ 0)
    (h0 : F 0 < 0) (hr : ∃ r, r < 0 ∧ 0 < F r)
    (hm : ∀ᶠ x : ℝ in atTop, F (-x) < 0) (hp : ∀ᶠ x : ℝ in atTop, 0 < F x) :
    ∃ l : ℝ, 0 < l ∧ F l = 0 ∧ 0 < deriv F l ∧
      ∀ x > 0, (F x = 0 ↔ x = l) ∧ (F x < 0 ↔ x < l) := by
  obtain ⟨r, hr, hr'⟩ := hr
  obtain ⟨m, hm, hm'⟩ := (hm.and (eventually_gt_atTop (-r))).exists
  obtain ⟨p, hp', hp⟩ := (hp.and (eventually_gt_atTop 0)).exists
  obtain ⟨u, hu, huz⟩ := intermediate_value_Ioo (by linarith : -m ≤ r)
    hF.continuousOn (show (0 : ℝ) ∈ Ioo (F (-m)) (F r) from ⟨hm,hr'⟩)
  obtain ⟨v, hv, hvz⟩ := intermediate_value_Ioo' hr.le hF.continuousOn
    (show (0 : ℝ) ∈ Ioo (F 0) (F r) from ⟨h0,hr'⟩)
  obtain ⟨l, hl, hlz⟩ := intermediate_value_Ioo hp.le hF.continuousOn
    (show (0 : ℝ) ∈ Ioo (F 0) (F p) from ⟨h0,hp'⟩)
  obtain ⟨hroots, _, _, hd⟩ := hz u v l (hu.2.trans hv.1) (hv.2.trans hl.1) huz hvz hlz
  have huniq (x : ℝ) (hx : 0 < x) : F x = 0 ↔ x = l := by
    refine ⟨fun h => ?_, fun h => h.symm ▸ hlz⟩
    exact ((hroots x h).resolve_left (hu.2.trans (hr.trans hx)).ne').resolve_left (hv.2.trans hx).ne'
  have hneg (x : ℝ) (hx : 0 < x) (h : x < l) : F x < 0 := by
    by_contra! hf
    have hfx := lt_of_le_of_ne hf (fun he => h.ne ((huniq _ hx).mp he.symm))
    obtain ⟨y, hy, hyz⟩ := intermediate_value_Ioo hx.le hF.continuousOn
      (show (0 : ℝ) ∈ Ioo (F 0) (F x) from ⟨h0,hfx⟩)
    exact (hy.2.trans h).ne ((huniq _ hy.1).mp hyz)
  have hpos (x : ℝ) (hx : l < x) : 0 < F x := by
    have hnx : F x ≠ 0 := mt (huniq _ (hl.1.trans hx)).mp hx.ne'
    by_contra! hf
    have hfx := lt_of_le_of_ne hf hnx
    by_cases hxp : x ≤ p
    · obtain ⟨y, hy, hyz⟩ := intermediate_value_Ioo hxp hF.continuousOn
        (show (0 : ℝ) ∈ Ioo (F x) (F p) from ⟨hfx,hp'⟩)
      exact (hx.trans hy.1).ne' ((huniq _ (hl.1.trans (hx.trans hy.1))).mp hyz)
    · obtain ⟨y, hy, hyz⟩ := intermediate_value_Ioo' (le_of_not_ge hxp) hF.continuousOn
        (show (0 : ℝ) ∈ Ioo (F x) (F p) from ⟨hfx,hp'⟩)
      exact (hl.2.trans hy.1).ne' ((huniq _ (hp.trans hy.1)).mp hyz)
  refine ⟨l, hl.1, hlz, ?_, fun x hx => ⟨huniq x hx, ?_, hneg _ hx⟩⟩
  · have hdiff := differentiableAt_of_deriv_ne_zero hd
    apply lt_of_le_of_ne _ hd.symm
    apply ge_of_tendsto hdiff.hasDerivAt.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    rw [smul_eq_mul, hlz, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hx.le) (hpos _ (lt_add_of_pos_right _ hx)).le
  · intro hn
    rcases lt_trichotomy x l with h | rfl | h
    · exact h
    · exact (hn.ne hlz).elim
    · exact (hn.not_ge (hpos _ h).le).elim

end SoftZeros

open SoftZeros

private theorem softRoots (hz : ExponentialFourTermZeros) (p : Param) (hp : p ∈ softIndexDomain) :
    ∃ l : ℝ, 0 < l ∧ kernel l p = 0 ∧ 0 < deriv (fun x => kernel x p) l ∧
      (∀ x > 0, (kernel x p = 0 ↔ x = l) ∧ (kernel x p < 0 ↔ x < l)) := by
  obtain ⟨a,b⟩ := p
  obtain ⟨ha,hab,hadd⟩ : 0 < a ∧ a < b ∧ a + b < 1/2 := hp
  have hb : b < 1/2 := by linarith
  have hb0 := ha.trans hab
  have hba := sub_pos.mpr hab
  let c : Fin 4 → ℝ := ![-2*a^2, 2*b^2, -b, a]
  let u : Fin 4 → ℝ := ![2*a^2-1, 2*b^2-1, -b, -a]
  let F (x : ℝ) := h x a - h x b
  have hF : F = fun x => ∑ i, c i * Real.exp (u i * x) := by
    funext x
    simp [F, h, gaussian, Fin.sum_univ_four, u, c]
    ring_nf
  have hc : ∀ i, c i ≠ 0 := by
    intro i
    fin_cases i <;> simp [c, ha.ne', hb0.ne']
  have hu : StrictMono u := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> norm_num [u] <;> nlinarith
  have hcont : Continuous F := by unfold F h gaussian; fun_prop
  have h0 : F 0 < 0 := by
    simp [F, h, gaussian]
    nlinarith only [mul_neg_of_pos_of_neg hba (show 2*(a+b)-1 < 0 by linarith)]
  obtain ⟨hm,hp⟩ := outer_signs ha hab hb
  obtain ⟨l, hl, hzl, hdl, hsgn⟩ := saturate hcont (by rw [hF]; exact hz c u hu hc)
    h0 (negative_sample ha hab hb) hm hp
  have hk (x : ℝ) : kernel x (a,b) = F x / (b-a) := by simp [kernel, hab.ne, F]
  refine ⟨l, hl, by rw [hk, hzl, zero_div], ?_, ?_⟩
  · simp_rw [hk]
    rw [deriv_div_const]
    exact div_pos hdl hba
  · intro x hx
    rw [hk, div_eq_zero_iff, or_iff_left hba.ne', div_lt_iff₀ hba, zero_mul]
    exact hsgn x hx

private theorem soft_equal {a b l : ℝ} (hab : a < b) (he : kernel l (a,b) = 0) :
    h l a = h l b := by
  simpa only [kernel, ite_eq_right hab.ne, div_eq_zero_iff, sub_eq_zero, or_iff_left hab.ne'] using he

private theorem softTheory (hz : ExponentialFourTermZeros) : SoftIndexTheory := by
  choose! L hL using softRoots hz
  refine ⟨L, ?_, ?_⟩
  · rintro ⟨a,b⟩ hp
    have hpL := hL (a,b) hp
    obtain ⟨ha,hab,hsum⟩ : 0 < a ∧ a < b ∧ a+b < 1/2 := hp
    obtain ⟨hl,hz₀,hd,hsg⟩ := hpL
    exact ⟨hl, hz₀, hd, hsg,
      (A09.root_data hl ha hab (by linarith) (soft_equal hab hz₀)).1⟩
  -- At the root for the larger left depth y, every smaller x has a negative
  -- kernel, since y is on the increasing branch. This orders the soft roots.
  intro b x hx y hy hxy
  have hxL := hL (x,b) hx
  have hyL := hL (y,b) hy
  obtain ⟨hx₀,hxb,_⟩ : 0 < x ∧ x < b ∧ x+b < 1/2 := hx
  obtain ⟨hy₀,hyb,hsum⟩ : 0 < y ∧ y < b ∧ y+b < 1/2 := hy
  obtain ⟨hl,he,_,_⟩ := hyL
  have heq := soft_equal hyb he
  obtain ⟨c,hc⟩ := A09.exists_peak hl
  have hyc := (hc.straddle hy₀ hyb (by linarith) heq).1
  have hlt := hc.left_mono ⟨hx₀.le, (hxy.trans hyc).le⟩ ⟨hy₀.le,hyc.le⟩ hxy
  apply (hxL.2.2.2 _ hl).2.mp
  simp only [kernel, ite_eq_right hxb.ne]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (hlt.trans_eq heq)) (sub_pos.mpr hxb)

/-- R12–R13. Each ordered product fiber has a single Gaussian minimizer,
and the unique positive soft exponent is simple and strictly antitone in a. -/
theorem a09 : a09Spec := fun hz => ⟨A09.shape, softTheory hz⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain

import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Finite Gaussian realization on closed subdomains

We solve the two stationarity equations at the proposed minimizer. To prove
strict minimality uniformly in the large exponent, we compare energies in
the original depths. Write `x = a' - a`, `y = b' - b`, and `d = a'b' - ab`.
The identity `d = b*x + a*y + x*y` cancels the linear terms by stationarity.
A lower bound for the remaining energy has the form
`A*x^2 + B*y^2 + C*x*y + 4*w*M*d^2`. Using `d = b'*x + a*y`, the determinant
test reduces to positive tangential curvature at the limit and a sufficiently
large fixed `M`. This comparison holds in an ambient neighborhood, including
on the diagonal, so no interior condition on the retained domain is needed.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain
open Filter Set
open scoped Topology Filter

noncomputable section
namespace A12

private def blend (p : Param) (v w K t : ℝ) := gaussian v t + w / K * gaussian K (t-z p)

/-- For Kd ≥ -2, square the tangent at Kd/2. To the left, positivity of
the exponential already gives a linear remainder, which dominates Md² near zero. -/
private theorem barrier (M : ℝ) : ∀ᶠ x : ℝ × ℝ in (atTop ×ˢ 𝓝 0),
    M * x.2^2 ≤ (Real.exp (x.1*x.2) - 1) / x.1 - x.2 := by
  have hk : Tendsto Prod.fst ((atTop : Filter ℝ) ×ˢ 𝓝 (0 : ℝ)) atTop := tendsto_fst
  have hd : Tendsto Prod.snd ((atTop : Filter ℝ) ×ˢ 𝓝 (0 : ℝ)) (𝓝 0) := tendsto_snd
  filter_upwards [hk.eventually (eventually_gt_atTop 0),
    hk.eventually (eventually_ge_atTop (4*M)),
    (hd.const_mul M).eventually (lt_mem_nhds (by norm_num : -(1/2:ℝ) < M*0))] with x hk hM hd
  rcases x with ⟨K,d⟩
  change 0 < K at hk
  change 4*M ≤ K at hM
  change -(1/2:ℝ) < M*d at hd
  change M*d^2 ≤ (Real.exp (K*d) - 1) / K - d
  rw [le_sub_iff_add_le, le_div_iff₀ hk]
  rcases le_total (-2 : ℝ) (K*d) with h | h
  · have hq := pow_le_pow_left₀ (by linarith : 0 ≤ K*d/2 + 1)
      (Real.add_one_le_exp (K*d/2)) 2
    rw [sq (Real.exp _), ← Real.exp_add, show K*d/2 + K*d/2 = K*d by ring] at hq
    linarith only [hq, mul_le_mul_of_nonneg_right hM (show 0 ≤ K*d^2 by positivity)]
  · have hneg : d < 0 := lt_of_not_ge fun h' => by linarith [mul_nonneg hk.le h']
    have hlin := mul_le_mul_of_nonpos_right hd.le hneg.le
    linarith only [h, Real.exp_pos (K*d), mul_le_mul_of_nonneg_right hlin hk.le]

private lemma blend_at_center {p : Param} (hp : p ∈ domain) (hz : 0 < z p)
    (v : ℝ) {w K : ℝ} (hw : 0 < w) (hK : 0 < K) :
    familyEnergy (blend p v w K) p ≤ energyAt v p + 10 * (w / K) := by
  have ha : 0 ≤ p.1 := hp.1
  have hb : 0 ≤ p.2 := ha.trans hp.2.1
  have hb' : p.2 ≤ 1/2 := hp.2.2
  have ha' := hp.2.1.trans hb'
  have small (t : ℝ) (ht : t ≤ z p) : w / K * gaussian K (t - z p) ≤ w / K := by
    apply mul_le_of_le_one_right (div_pos hw hK).le
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr ht))
  unfold energyAt familyEnergy FivePointMonotone.Foundation.depthEnergy blend
  linarith only [small (-p.1) (by linarith), small (-p.2) (by linarith),
    small (p.1*p.2) le_rfl, small (2*p.1^2-1) (by nlinarith), small (2*p.2^2-1) (by nlinarith)]

private lemma blend_below (p q : Param) (v : ℝ) {w K : ℝ} (hw : 0 < w) (hK : 0 < K) :
    energyAt v q + 4 * (w / K * gaussian K (z q - z p)) ≤ familyEnergy (blend p v w K) q := by
  have pos (t : ℝ) : 0 ≤ w / K * gaussian K (t - z p) :=
    mul_nonneg (div_pos hw hK).le (Real.exp_pos _).le
  unfold energyAt familyEnergy FivePointMonotone.Foundation.depthEnergy blend
  change _ + 4 * (w / K * gaussian K (q.1*q.2 - z p)) ≤ _
  linarith only [pos (-q.1), pos (-q.2), pos (2*q.1^2-1), pos (2*q.2^2-1)]

private lemma blend_rise {p q : Param} (hz : z p < z q) (v : ℝ) {w K : ℝ}
    (hw : 0 < w) (hK : 0 < K) :
    K * (2*w*(z q-z p)^2) ≤ familyEnergy (blend p v w K) q := by
  have he : (K * (z q - z p))^2 / 2 ≤ gaussian K (z q - z p) := by
    simpa [gaussian] using Real.pow_div_factorial_le_exp (K * (z q - z p))
      (mul_pos hK (sub_pos.mpr hz)).le 2
  have he₀ : 0 ≤ energyAt v q := by
    unfold energyAt familyEnergy FivePointMonotone.Foundation.depthEnergy gaussian
    positivity
  refine le_trans ?_ (blend_below p q v hw hK)
  refine le_add_of_nonneg_of_le he₀ ?_
  calc
    _ = 4 * (w / K * ((K * (z q - z p))^2 / 2)) := by field_simp; ring
    _ ≤ _ := by gcongr

private lemma soft_cont : Continuous (fun x : ℝ × Param => energyAt x.1 x.2) := by
  unfold energyAt familyEnergy FivePointMonotone.Foundation.depthEnergy gaussian
  fun_prop

private lemma domain_bounded {Ω : Set Param} (hc : IsClosed Ω) (hs : Ω ⊆ domain) :
    IsCompact Ω := by
  apply (isCompact_Icc (a := ((0,0) : Param)) (b := ((1/2,1/2) : Param))).of_isClosed_subset hc
  intro q hq
  obtain ⟨ha, hab, hb⟩ := hs hq
  exact ⟨⟨ha, ha.trans hab⟩, ⟨hab.trans hb, hb⟩⟩

private lemma strict_soft {Ω : Set Param} {p q : Param} {l : ℝ}
    (hu : uniqueMinOn (gaussian l) (constrained Ω (z p)) p) (hq : q ∈ Ω)
    (hne : q ≠ p) (hz : z q ≤ z p) : energyAt l p < energyAt l q := by
  have hp := (hu p).mpr rfl
  have hm : q ∈ constrained Ω (z p) := ⟨hq,hz⟩
  exact lt_of_le_of_ne (hp.2 q hm) fun he =>
    hne ((hu q).mp ⟨hm, fun x hx => he.symm.le.trans (hp.2 x hx)⟩)

/-- A compactness argument upgrades local strict minimality to the whole domain.
Below the target product use uniqueness for the soft potential. Above it, the
hard term grows without bound, locally uniformly about each competitor. -/
private theorem globalize {Ω : Set Param} {p : Param} {l r : ℝ}
    (hc : IsClosed Ω) (hs : Ω ⊆ domain) (hp : 0 < z p) (hr : 0 < r)
    (hu : uniqueMinOn (gaussian l) (constrained Ω (z p)) p)
    (P : (ℝ × ℝ) × ℝ → Prop)
    (hloc : ∀ᶠ x : ((ℝ × ℝ) × ℝ) × Param in ((𝓝 (l,r) ×ˢ atTop) ×ˢ 𝓝 p),
      P x.1 → x.2 ≠ p →
        familyEnergy (blend p x.1.1.1 x.1.1.2 x.1.2) p <
        familyEnergy (blend p x.1.1.1 x.1.1.2 x.1.2) x.2) :
    ∀ᶠ x : (ℝ × ℝ) × ℝ in 𝓝 (l,r) ×ˢ atTop, P x →
      uniqueMinOn (blend p x.1.1 x.1.2 x.2) Ω p := by
  have hΩ := domain_bounded hc hs
  have hpΩ : p ∈ Ω := ((hu p).mpr rfl).1.1
  let F : Filter ((ℝ × ℝ) × ℝ) := 𝓝 (l,r) ×ˢ atTop
  let E (x : (ℝ × ℝ) × ℝ) := familyEnergy (blend p x.1.1 x.1.2 x.2)
  have hall : ∀ᶠ y in F ×ˢ 𝓝ˢ Ω, P y.1 → y.2 ≠ p → E y.1 p < E y.1 y.2 := by
    apply hΩ.mem_prod_nhdsSet_of_forall
    intro q hq
    by_cases he : q = p
    · subst q
      exact hloc
    let G := F ×ˢ 𝓝 q
    have hvw : Tendsto (fun y : ((ℝ × ℝ) × ℝ) × Param => y.1.1) G (𝓝 (l,r)) :=
      tendsto_fst.comp tendsto_fst
    have hv := hvw.fst_nhds
    have hw := hvw.snd_nhds
    have hK : Tendsto (fun y : ((ℝ × ℝ) × ℝ) × Param => y.1.2) G atTop :=
      tendsto_snd.comp tendsto_fst
    have hq' : Tendsto (fun y : ((ℝ × ℝ) × ℝ) × Param => y.2) G (𝓝 q) := tendsto_snd
    have hcenter : Tendsto (fun y => energyAt y.1.1.1 p + 10 * (y.1.1.2 / y.1.2))
        G (𝓝 (energyAt l p)) := by
      simpa only [Function.comp_def, mul_zero, add_zero] using
        ((soft_cont.tendsto (l,p)).comp (hv.prodMk_nhds (tendsto_const_nhds (x := p)))).add
          ((hw.div_atTop hK).const_mul 10)
    have hwpos := hw.eventually_const_lt hr
    have hkpos := hK.eventually (eventually_gt_atTop 0)
    rcases le_or_gt (z q) (z p) with hz | hz
    · have hcomp := (soft_cont.tendsto (l,q)).comp (hv.prodMk_nhds hq')
      have hlt := hcenter.eventually_lt hcomp (strict_soft hu hq he hz)
      filter_upwards [hwpos,hkpos,hlt] with y hw' hk' hy
      intro _ _
      refine (blend_at_center (hs hpΩ) hp _ hw' hk').trans_lt (hy.trans_le ?_)
      refine le_trans (le_add_of_nonneg_right ?_) (blend_below _ _ _ hw' hk')
      exact mul_nonneg (by norm_num) (mul_nonneg (div_pos hw' hk').le (Real.exp_pos _).le)
    · have hprod := (show Continuous z by unfold z; fun_prop).continuousAt.tendsto.comp hq'
      have hd := hprod.sub_const (z p)
      have hbound := ((hw.const_mul 2).mul (hd.pow 2))
      have hbig := hK.atTop_mul_pos (mul_pos (by positivity) (pow_pos (sub_pos.mpr hz) 2)) hbound
      have hlt := (hcenter.eventually_lt_const (lt_add_one _)).and
        (hbig.eventually (eventually_gt_atTop (energyAt l p + 1)))
      filter_upwards [hwpos,hkpos,hlt,hprod.eventually_const_lt hz] with y hw' hk' hy hyz
      intro _ _
      exact (blend_at_center (hs hpΩ) hp _ hw' hk').trans_lt
        ((hy.1.trans hy.2).trans_le (blend_rise hyz _ hw' hk'))
  filter_upwards [hall.curry] with x hx
  intro hpx q
  have hstrict := hx.self_of_nhdsSet
  constructor
  · intro hm
    by_contra hne
    exact (hstrict q hm.1 hpx hne).not_ge (hm.2 p hpΩ)
  · rintro rfl
    refine ⟨hpΩ, fun y hy => ?_⟩
    by_cases he : y = q
    · rw [he]
    · exact (hstrict y hy hpx he).le

/- Split the energy into two one-variable terms and the four cross pairs.
The hard one-variable terms will only need their supporting lines. -/
private def axis (l a : ℝ) : ℝ := 2 * gaussian l (-a) + gaussian l (2 * a^2 - 1)

private def axisD (l a : ℝ) : ℝ :=
  -2 * l * gaussian l (-a) + 4 * a * l * gaussian l (2 * a^2 - 1)

private def axisDD (l a : ℝ) : ℝ :=
  2 * l^2 * gaussian l (-a) + (4 * l + 16 * a^2 * l^2) * gaussian l (2 * a^2 - 1)

private def cross (p : Param) (v w : ℝ) : ℝ := 4 * (v * gaussian v (z p) + w)

private def normal (p : Param) (l : ℝ) : ℝ := axisD l p.1 / p.2 + 4 * l * gaussian l (z p)

private def tangent (p : Param) (l : ℝ) : ℝ := axisD l p.2 - axisD l p.1 * (p.1 / p.2)

/-- The limiting value of the hard weight. -/
private def limitWeight (p : Param) (l : ℝ) : ℝ := -normal p l / 4

private def hardD (p : Param) (K a : ℝ) : ℝ :=
  -2 * gaussian K (-a - z p) + 4 * a * gaussian K (2 * a^2 - 1 - z p)

private def stationary (p : Param) (x : (ℝ × ℝ) × ℝ) : Prop :=
  let v := x.1.1
  let w := x.1.2
  let K := x.2
  axisD v p.1 + w * hardD p K p.1 + cross p v w * p.2 = 0 ∧
  axisD v p.2 + w * hardD p K p.2 + cross p v w * p.1 = 0

private lemma axis_deriv (l a : ℝ) : HasDerivAt (axis l) (axisD l a) a := by
  have d := hasDerivAt_id' a
  have h₁ := ((d.fun_neg.const_mul l).exp).const_mul 2
  have h₂ := ((((d.fun_pow 2).const_mul 2).sub_const 1).const_mul l).exp
  refine (h₁.fun_add h₂).congr_deriv ?_
  unfold axisD gaussian
  norm_num
  ring

private lemma axisD_deriv (l a : ℝ) : HasDerivAt (axisD l) (axisDD l a) a := by
  have d := hasDerivAt_id' a
  have h₁ := ((d.fun_neg.const_mul l).exp).const_mul (-2*l)
  have h₂ := ((((d.fun_pow 2).const_mul 2).sub_const 1).const_mul l).exp
  refine (h₁.fun_add (((d.const_mul 4).mul_const l).fun_mul h₂)).congr_deriv ?_
  unfold axisDD gaussian
  norm_num
  ring

private lemma axisDD_pos {l : ℝ} (hl : 0 < l) (a : ℝ) : 0 < axisDD l a := by
  unfold axisDD gaussian
  positivity

private lemma split_energy (l a b : ℝ) :
    energyAt l (a, b) = axis l a + axis l b + 4 * gaussian l (a*b) := by
  unfold energyAt familyEnergy Foundation.depthEnergy axis
  dsimp
  ring

/-- Taylor with a moving parameter. The intermediate point lies between the
two depths, so its curvature has the desired limit as both inputs vary. -/
private lemma axis_taylor (v a x : ℝ) :
    ∃ c ∈ uIcc a x, axis v x - axis v a =
      axisD v a * (x-a) + axisDD v c / 2 * (x-a)^2 := by
  by_cases h : a = x
  · subst x
    exact ⟨a, left_mem_uIcc, by ring⟩
  have smooth : ContDiff ℝ ((↑(1 : ℕ) : WithTop ℕ∞) + 1) (axis v) := by
    unfold axis gaussian
    fun_prop
  obtain ⟨c, hc, he⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h smooth.contDiffOn
  refine ⟨c, Ioo_subset_Icc_self hc, ?_⟩
  have hd : derivWithin (axis v) (uIcc a x) a = axisD v a :=
    (axis_deriv _ _).hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc h _ left_mem_uIcc)
  have hd₂ : iteratedDeriv (1+1) (axis v) c = axisDD v c := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (axis v) = axisD v from
      funext fun y => (axis_deriv _ y).deriv, (axisD_deriv _ _).deriv]
  rw [hd₂, show 1 = (0:ℕ)+1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval,
    iteratedDerivWithin_one, hd] at he
  norm_num [Nat.factorial] at he
  linarith

private lemma axisDD_tendsto {ι : Type*} {f : Filter ι} {v x : ι → ℝ} {l a : ℝ}
    (hv : Tendsto v f (𝓝 l)) (hx : Tendsto x f (𝓝 a)) :
    Tendsto (fun i => axisDD (v i) (x i) / 2) f (𝓝 (axisDD l a / 2)) := by
  have hcont : Continuous (fun y : ℝ × ℝ => axisDD y.1 y.2 / 2) := by
    unfold axisDD gaussian
    fun_prop
  simpa only [Function.comp_def] using (hcont.tendsto (l,a)).comp (hv.prodMk_nhds hx)

private lemma moving_taylor {ι : Type*} {f : Filter ι} {v x : ι → ℝ} {l a : ℝ}
    (hv : Tendsto v f (𝓝 l)) (hx : Tendsto x f (𝓝 a)) :
    ∃ A : ι → ℝ, Tendsto A f (𝓝 (axisDD l a / 2)) ∧
      ∀ i, axis (v i) (x i) - axis (v i) a =
        axisD (v i) a * (x i - a) + A i * (x i - a)^2 := by
  choose c hc he using fun i => axis_taylor (v i) a (x i)
  have ha : Tendsto (fun _ : ι => a) f (𝓝 a) := tendsto_const_nhds
  have tc : Tendsto c f (𝓝 a) := (ha.uIcc hx).of_smallSets (Eventually.of_forall hc)
  exact ⟨fun i => axisDD (v i) (c i) / 2, axisDD_tendsto hv tc, he⟩

/- Recover the same normal derivative and tangential curvature test in the
two charts used by the hypotheses. -/
private lemma product_eq (l u : ℝ) {b : ℝ} (hb : b ≠ 0) :
    productEnergy l u b = axis l (u/b) + axis l b + 4 * gaussian l u := by
  rw [productEnergy, split_energy, div_mul_cancel₀ _ hb]

private lemma product_normal (p : Param) (l : ℝ) (hb : p.2 ≠ 0) :
    deriv (fun u => productEnergy l u p.2) (z p) = normal p l := by
  have de := (axis_deriv l (z p / p.2)).comp (z p) ((hasDerivAt_id' (z p)).div_const p.2)
  have dg := ((hasDerivAt_id' (z p)).const_mul l).exp.const_mul 4
  apply HasDerivAt.deriv
  refine (((de.add_const (axis l p.2)).fun_add dg).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun x => product_eq l x hb)
  rw [z, mul_div_cancel_right₀ _ hb]
  unfold normal gaussian z
  ring

private lemma product_tangent_at (l u : ℝ) {b : ℝ} (hb : b ≠ 0) :
    deriv (productEnergy l u) b = tangent (u/b, b) l := by
  have dq := (hasDerivAt_const b u).fun_div (hasDerivAt_id' b) hb
  have de := (axis_deriv l (u/b)).comp b dq
  apply HasDerivAt.deriv
  refine (((de.fun_add (axis_deriv l b)).add_const (4 * gaussian l u)).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · dsimp [tangent]
    field_simp
    ring
  · filter_upwards [eventually_ne_nhds hb] with y hy using product_eq l u hy

private lemma product_tangent (p : Param) (l : ℝ) (hb : p.2 ≠ 0) :
    deriv (productEnergy l (z p)) p.2 = tangent p l := by
  rw [product_tangent_at _ _ hb, z, mul_div_cancel_right₀ _ hb]

private lemma product_curvature (p : Param) (l : ℝ) (hb : p.2 ≠ 0) :
    deriv (deriv (productEnergy l (z p))) p.2 =
    (axisDD l p.1 * p.1^2 + axisDD l p.2 * p.2^2 + 2 * axisD l p.1 * p.1) / p.2^2 := by
  have dq := (hasDerivAt_const p.2 (z p)).fun_div (hasDerivAt_id' p.2) hb
  have de := (axisD_deriv l (z p/p.2)).comp p.2 dq
  have db := dq.fun_div (hasDerivAt_id' p.2) hb
  apply HasDerivAt.deriv
  refine (((axisD_deriv l p.2).fun_sub (de.fun_mul db)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp only [Function.comp_apply, z]
    rw [mul_div_cancel_right₀ _ hb]
    field_simp
    ring
  · filter_upwards [eventually_ne_nhds hb] with y hy using product_tangent_at l (z p) hy

private lemma symmetric_normal {s : ℝ} (hs : 0 < s) (l : ℝ) :
    deriv (fun u => symmetricProductEnergy l u 0) (s^2) = normal (square s) l := by
  have dq := Real.hasDerivAt_sqrt (pow_ne_zero 2 hs.ne')
  have de := (axis_deriv l (Real.sqrt (s^2))).comp (s^2) dq
  have dg := ((hasDerivAt_id' (s^2)).const_mul l).exp.const_mul 4
  apply HasDerivAt.deriv
  refine (((de.fun_add de).fun_add dg).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [Real.sqrt_sq hs.le]
    dsimp [normal, square, z, gaussian]
    rw [sq]
    field_simp
    ring
  · filter_upwards [eventually_gt_nhds (sq_pos_of_pos hs)] with u hu
    dsimp [symmetricProductEnergy, Function.comp_apply]
    rw [split_energy, neg_zero, Real.exp_zero, mul_one, Real.mul_self_sqrt hu.le, gaussian]

private lemma symmetric_tangent_at {s : ℝ} (hs : 0 < s) (l t : ℝ) :
    deriv (symmetricProductEnergy l (s^2)) t =
      axisD l (s * Real.exp t) * (s * Real.exp t) -
      axisD l (s * Real.exp (-t)) * (s * Real.exp (-t)) := by
  have da := ((hasDerivAt_id' t).fun_neg.exp).const_mul s
  have db := (Real.hasDerivAt_exp t).const_mul s
  have de := (axis_deriv l _).comp t da
  have df := (axis_deriv l _).comp t db
  apply HasDerivAt.deriv
  refine (((de.fun_add df).add_const (4 * gaussian l (s^2))).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · ring
  · refine Eventually.of_forall fun y => ?_
    dsimp [symmetricProductEnergy, Function.comp_apply]
    rw [split_energy, Real.sqrt_sq hs.le, mul_mul_mul_comm, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one, sq]

private lemma symmetric_curvature {s : ℝ} (hs : 0 < s) (l : ℝ) :
    deriv (deriv (symmetricProductEnergy l (s^2))) 0 =
      2 * axisDD l s * s^2 + 2 * axisD l s * s := by
  have da := ((hasDerivAt_id' (0 : ℝ)).fun_neg.exp).const_mul s
  have db := (Real.hasDerivAt_exp 0).const_mul s
  have de := ((axisD_deriv l _).comp 0 da).fun_mul da
  have df := ((axisD_deriv l _).comp 0 db).fun_mul db
  apply HasDerivAt.deriv
  refine ((df.fun_sub de).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall (symmetric_tangent_at hs l))
  simp only [Function.comp_apply, neg_zero, Real.exp_zero, mul_one]
  ring

/-- At the limiting weight the radial force cancels. This converts
the curvature in the chart to the restriction of a quadratic form to
the tangent vector (a, -b). -/
private def bends (p : Param) (l : ℝ) : Prop :=
  0 < axisDD l p.1 * p.1^2 + axisDD l p.2 * p.2^2 + 2 * axisD l p.1 * p.1

private lemma tangent_positive {p : Param} {l : ℝ} (hb : p.2 ≠ 0) (hc : bends p l) :
    0 < axisDD l p.1 / 2 * p.1^2 + axisDD l p.2 / 2 * p.2^2 -
      cross p l (limitWeight p l) * p.1 * p.2 := by
  have h : cross p l (limitWeight p l) * p.2 = -axisD l p.1 := by
    unfold cross limitWeight normal
    field_simp
    ring
  unfold bends at hc
  rw [mul_right_comm (cross _ _ _) p.1, h]
  linarith

/-- Add a multiple of the squared product increment. The coefficient
of this multiple in the determinant is the tangential curvature. -/
private def det (A B C a b m : ℝ) : ℝ :=
  4 * A * B - C^2 + 4 * m * (A * a^2 + B * b^2 - C * a * b)

private lemma choose_penalty {A B C a b r : ℝ} (hA : 0 < A) (hB : 0 < B) (hr : 0 < r)
    (hc : 0 < A * a^2 + B * b^2 - C * a * b) :
    ∃ M : ℝ, 0 < M ∧ 0 < det A B C a b (4*r*M) := by
  let d := A * a^2 + B * b^2 - C * a * b
  have hd : 0 < d := hc
  refine ⟨(C^2+1) / (16*r*d), by positivity, ?_⟩
  have h : 4 * (4*r*((C^2+1) / (16*r*d))) * d = C^2+1 := by
    field_simp
    norm_num
  change 0 < 4*A*B - C^2 + 4 * (4*r*((C^2+1) / (16*r*d))) * d
  rw [h]
  linarith [mul_pos hA hB]

private lemma quadratic_pos {A B C a b m x y : ℝ} (hA : 0 < A) (hm : 0 < m)
    (hd : 0 < det A B C a b m) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < A * x^2 + B * y^2 + C * x * y + m * (b*x+a*y)^2 := by
  by_cases hy : y = 0
  · subst y
    have hx := hne.resolve_right (not_not.mpr rfl)
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact add_pos_of_pos_of_nonneg (mul_pos hA (sq_pos_of_ne_zero hx))
      (mul_nonneg hm.le (sq_nonneg _))
  apply pos_of_mul_pos_right _ (show 0 ≤ 4 * (A + m*b^2) by positivity)
  have he :
      4*(A+m*b^2)*(A*x^2+B*y^2+C*x*y+m*(b*x+a*y)^2) =
        (2*(A+m*b^2)*x+(C+2*m*a*b)*y)^2 + det A B C a b m * y^2 := by
    unfold det
    ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))

private lemma stable_quadratic {ι : Type*} {f : Filter ι} {p : Param} {l : ℝ}
    {A B v w b : ι → ℝ} (hl : 0 < l) (hb : p.2 ≠ 0) (hc : bends p l)
    (hr : 0 < limitWeight p l) (hA : Tendsto A f (𝓝 (axisDD l p.1 / 2)))
    (hB : Tendsto B f (𝓝 (axisDD l p.2 / 2))) (hv : Tendsto v f (𝓝 l))
    (hw : Tendsto w f (𝓝 (limitWeight p l))) (hbt : Tendsto b f (𝓝 p.2)) :
    ∃ M : ℝ, ∀ᶠ i in f, ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 →
      0 < A i*x^2 + B i*y^2 + cross p (v i) (w i)*x*y +
        4*w i*M*(b i*x+p.1*y)^2 := by
  have ha := div_pos (axisDD_pos hl p.1) (by norm_num : (0:ℝ) < 2)
  have hbb := div_pos (axisDD_pos hl p.2) (by norm_num : (0:ℝ) < 2)
  obtain ⟨M, hm, hd⟩ := choose_penalty ha hbb hr (tangent_positive hb hc)
  refine ⟨M, ?_⟩
  have hcross : Tendsto (fun i => cross p (v i) (w i)) f (𝓝 (cross p l (limitWeight p l))) := by
    unfold cross gaussian
    exact tendsto_const_nhds.mul ((hv.mul (hv.mul_const _).rexp).add hw)
  have hdet :
      Tendsto (fun i => det (A i) (B i) (cross p (v i) (w i)) p.1 (b i) (4*w i*M)) f
        (𝓝 (det (axisDD l p.1 / 2) (axisDD l p.2 / 2) (cross p l (limitWeight p l))
          p.1 p.2 (4*limitWeight p l*M))) := by
    unfold det
    exact (((hA.const_mul 4).mul hB).sub (hcross.pow 2)).add
      ((((hw.const_mul 4).mul_const M).const_mul 4).mul
        (((hA.mul_const _).add (hB.mul (hbt.pow 2))).sub ((hcross.mul_const _).mul hbt)))
  filter_upwards [hdet.eventually (lt_mem_nhds hd), hA.eventually (lt_mem_nhds ha),
    hw.eventually (lt_mem_nhds hr)] with i hdi hai hwi x y hne
  exact quadratic_pos hai (mul_pos (mul_pos (by norm_num) hwi) hm) hdi hne

private lemma gaussian_support (v x y : ℝ) :
    v * gaussian v x * (y-x) ≤ gaussian v y - gaussian v x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v * (y-x)))
    (Real.exp_pos (v*x)).le
  rw [← Real.exp_add, show v*x + v*(y-x) = v*y by ring] at h
  unfold gaussian
  linarith only [h]

private def hardAxis (p : Param) (K a : ℝ) : ℝ :=
  2 * gaussian K (-a - z p) + gaussian K (2*a^2 - 1 - z p)

private lemma hard_support (p : Param) {K w : ℝ} (hK : 0 < K) (hw : 0 < w) (a x : ℝ) :
    w * hardD p K a * (x-a) ≤ w / K * (hardAxis p K x - hardAxis p K a) := by
  have h₁ := gaussian_support K (-a-z p) (-x-z p)
  have h₂ := gaussian_support K (2*a^2-1-z p) (2*x^2-1-z p)
  have h₃ : 0 ≤ K * gaussian K (2*a^2-1-z p) * (x-a)^2 :=
    mul_nonneg (mul_nonneg hK.le (Real.exp_pos _).le) (sq_nonneg _)
  have h : K * hardD p K a * (x-a) ≤ hardAxis p K x - hardAxis p K a := by
    unfold hardD hardAxis
    linarith only [h₁,h₂,h₃]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (div_pos hw hK).le)
  field_simp

private lemma split_blend (p q : Param) (v w K : ℝ) :
    familyEnergy (blend p v w K) q =
      axis v q.1 + axis v q.2 + 4 * gaussian v (z q) +
      w / K * (hardAxis p K q.1 + hardAxis p K q.2 + 4 * gaussian K (z q-z p)) := by
  unfold familyEnergy Foundation.depthEnergy blend axis hardAxis z
  ring

/-- Before imposing stationarity, keep the linear terms in both
depths and the linear term in the product separate. -/
private lemma blend_bound {p q : Param} {v w K A B M : ℝ} (hK : 0 < K) (hw : 0 < w)
    (ha : axis v q.1 - axis v p.1 = axisD v p.1 * (q.1-p.1) + A * (q.1-p.1)^2)
    (hb : axis v q.2 - axis v p.2 = axisD v p.2 * (q.2-p.2) + B * (q.2-p.2)^2)
    (hz : M * (z q-z p)^2 ≤ (Real.exp (K*(z q-z p))-1)/K - (z q-z p)) :
    A * (q.1-p.1)^2 + B * (q.2-p.2)^2 +
        (axisD v p.1 + w * hardD p K p.1) * (q.1-p.1) +
        (axisD v p.2 + w * hardD p K p.2) * (q.2-p.2) +
        cross p v w * (z q-z p) + 4*w*M*(z q-z p)^2 ≤
      familyEnergy (blend p v w K) q - familyEnergy (blend p v w K) p := by
  have hsoft := gaussian_support v (z p) (z q)
  have hhard := mul_le_mul_of_nonneg_left hz hw.le
  have hzero : gaussian K (z p-z p) = 1 := by simp [gaussian]
  change w * _ ≤ w * ((gaussian K (z q-z p) - 1) / K - (z q-z p)) at hhard
  rw [split_blend, split_blend, hzero]
  unfold cross
  have h₁ := hard_support p hK hw p.1 q.1
  have h₂ := hard_support p hK hw p.2 q.2
  simp only [div_eq_mul_inv] at hhard h₁ h₂ ⊢
  linarith only [ha, hb, hsoft, hhard, h₁, h₂]

private lemma stationary_bound {p q : Param} {v w K A B M : ℝ} (hK : 0 < K) (hw : 0 < w)
    (ha : axis v q.1 - axis v p.1 = axisD v p.1 * (q.1-p.1) + A * (q.1-p.1)^2)
    (hb : axis v q.2 - axis v p.2 = axisD v p.2 * (q.2-p.2) + B * (q.2-p.2)^2)
    (hz : M * (z q-z p)^2 ≤ (Real.exp (K*(z q-z p))-1)/K - (z q-z p))
    (hs : stationary p ((v,w),K)) :
    A*(q.1-p.1)^2 + B*(q.2-p.2)^2 + cross p v w*(q.1-p.1)*(q.2-p.2) +
      4*w*M*(q.2*(q.1-p.1) + p.1*(q.2-p.2))^2 ≤
        familyEnergy (blend p v w K) q - familyEnergy (blend p v w K) p := by
  apply le_trans (le_of_eq ?_) (blend_bound hK hw ha hb hz)
  obtain ⟨hs₁, hs₂⟩ := hs
  dsimp only at hs₁ hs₂
  rw [eq_neg_of_add_eq_zero_left hs₁, eq_neg_of_add_eq_zero_left hs₂]
  unfold z
  ring

/-- At any exact stationary point with the prescribed parameters, the
two Taylor remainders and the radial barrier give strict local minimality.
The size of the neighborhood works uniformly as the exponent grows. -/
private lemma local_min {p : Param} {l : ℝ} (hl : 0 < l) (hb : p.2 ≠ 0)
    (hc : bends p l) (hr : 0 < limitWeight p l) :
    ∀ᶠ x : ((ℝ × ℝ) × ℝ) × Param in
      ((𝓝 (l,limitWeight p l) ×ˢ atTop) ×ˢ 𝓝 p),
      stationary p x.1 → x.2 ≠ p →
        familyEnergy (blend p x.1.1.1 x.1.1.2 x.1.2) p <
        familyEnergy (blend p x.1.1.1 x.1.1.2 x.1.2) x.2 := by
  let F : Filter (((ℝ × ℝ) × ℝ) × Param) := (𝓝 (l,limitWeight p l) ×ˢ atTop) ×ˢ 𝓝 p
  have hvw : Tendsto (fun x => x.1.1) F (𝓝 (l,limitWeight p l)) :=
    tendsto_fst.comp tendsto_fst
  have hk : Tendsto (fun x => x.1.2) F atTop := tendsto_snd.comp tendsto_fst
  have hq : Tendsto (fun x => x.2) F (𝓝 p) := tendsto_snd
  have hv := hvw.fst_nhds
  have hw := hvw.snd_nhds
  have hdz : Tendsto (fun x => z x.2-z p) F (𝓝 0) := by
    have hz : Tendsto (fun x => z x.2) F (𝓝 (z p)) := hq.fst_nhds.mul hq.snd_nhds
    simpa only [sub_self] using hz.sub_const (z p)
  obtain ⟨A, hA, ha⟩ := moving_taylor hv hq.fst_nhds
  obtain ⟨B, hB, hb'⟩ := moving_taylor hv hq.snd_nhds
  obtain ⟨M, hM⟩ := stable_quadratic hl hb hc hr hA hB hv hw hq.snd_nhds
  filter_upwards [hM, hw.eventually_const_lt hr, hk.eventually (eventually_gt_atTop 0),
    (hk.prodMk hdz).eventually (barrier M)] with x hm hw' hk' hz hs hne
  have hd : x.2.1-p.1 ≠ 0 ∨ x.2.2-p.2 ≠ 0 := by
    by_contra! h
    exact hne (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  exact sub_pos.mp ((hm _ _ hd).trans_le
    (stationary_bound hk' hw' (ha x) (hb' x) hz hs))

/-- A simple zero with positive derivative survives a small continuous
perturbation. A prescribed neighborhood of the parameters is respected. -/
private lemma perturbed_root {T : ℝ → ℝ} {J : ℝ → ℝ → ℝ} {l : ℝ}
    (hzero : T l = 0) (hder : 0 < deriv T l)
    (hc : ∀ K, Continuous (fun v => J v K))
    (ht : ∀ v, Tendsto (J v) atTop (𝓝 (T v)))
    (P : ℝ × ℝ → Prop) (hp : ∀ᶠ y in 𝓝 l ×ˢ atTop, P y) :
    ∀ᶠ K in atTop, ∃ v, P (v,K) ∧ J v K = 0 := by
  obtain ⟨U, hU, D, hD, hrect⟩ := eventually_prod_iff.mp hp
  have hdiff := differentiableAt_of_deriv_ne_zero hder.ne'
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).eventually_const_lt hder
  have hsign : ∀ᶠ x in 𝓝 l, U x ∧ (x < l → T x < 0) ∧ (l < x → 0 < T x) := by
    filter_upwards [hU, eventually_nhdsWithin_iff.mp hsl] with x hx hs
    refine ⟨hx, ?_, ?_⟩
    · intro hxl
      have h := hs (show x ≠ l from hxl.ne)
      rw [slope_def_field, hzero, sub_zero, div_pos_iff] at h
      exact (h.resolve_left fun h => (sub_neg.mpr hxl).not_ge h.2.le).1
    · intro hlx
      have h := hs (show x ≠ l from hlx.ne')
      rw [slope_def_field, hzero, sub_zero, div_pos_iff] at h
      exact (h.resolve_right fun h => (sub_pos.mpr hlx).not_ge h.2.le).1
  obtain ⟨a,b,⟨hal,hlb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hsign
  obtain ⟨c,hac,hcl⟩ := exists_between hal
  obtain ⟨d,hld,hdb⟩ := exists_between hlb
  have hneg := (hab (show c ∈ Ioo a b from ⟨hac,hcl.trans hlb⟩)).2.1 hcl
  have hpos := (hab (show d ∈ Ioo a b from ⟨hal.trans hld,hdb⟩)).2.2 hld
  filter_upwards [hD, (ht c).eventually_lt_const hneg,
    (ht d).eventually_const_lt hpos] with K hK h₁ h₂
  obtain ⟨v, hv, he⟩ := intermediate_value_Ioo (hcl.trans hld).le (hc K).continuousOn
    (show (0:ℝ) ∈ Ioo (J c K) (J d K) from ⟨h₁,h₂⟩)
  have hv' : v ∈ Ioo a b := ⟨hac.trans hv.1,hv.2.trans hdb⟩
  exact ⟨v, hrect (hab hv').1 hK, he⟩

/- Solve the normal equation for the hard weight first. Its denominator
and the remaining tangential perturbation only involve the hard exponent. -/
private def denom (p : Param) (K : ℝ) : ℝ := hardD p K p.1 / p.2 + 4

private def drift (p : Param) (K : ℝ) : ℝ :=
  hardD p K p.2 - hardD p K p.1 * (p.1/p.2)

private def weight (p : Param) (v K : ℝ) : ℝ := -normal p v / denom p K

private def adjusted (p : Param) (v K : ℝ) : ℝ := tangent p v + weight p v K * drift p K

private lemma exact_stationary {p : Param} {v K : ℝ} (hb : p.2 ≠ 0) (hd : denom p K ≠ 0)
    (h : adjusted p v K = 0) : stationary p ((v, weight p v K), K) := by
  have hn : normal p v + weight p v K * denom p K = 0 := by
    rw [weight, div_mul_cancel₀ _ hd, add_neg_cancel]
  have ha : axisD v p.1 + weight p v K * hardD p K p.1 +
      cross p v (weight p v K) * p.2 = 0 := by
    calc
      _ = (normal p v + weight p v K * denom p K) * p.2 := by
        unfold normal denom cross
        field_simp
        ring
      _ = 0 := by rw [hn,zero_mul]
  refine ⟨ha, ?_⟩
  dsimp only
  calc
    _ = adjusted p v K + (axisD v p.1 + weight p v K * hardD p K p.1 +
        cross p v (weight p v K) * p.2) * (p.1/p.2) := by
      unfold adjusted tangent drift
      field_simp
      ring
    _ = 0 := by rw [ha,h,zero_mul,add_zero]

private lemma hard_limits {p : Param} (hp : p ∈ domain) (hz : 0 < z p) :
    Tendsto (denom p) atTop (𝓝 4) ∧ Tendsto (drift p) atTop (𝓝 0) := by
  have gauss (t : ℝ) (ht : t < 0) : Tendsto (fun K => gaussian K t) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg ht)
  have small (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1/2) :
      Tendsto (fun K => hardD p K a) atTop (𝓝 0) := by
    have h₁ := gauss (-a-z p) (by linarith)
    have h₂ := gauss (2*a^2-1-z p) (by nlinarith)
    simpa only [mul_zero,add_zero] using!
      (h₁.const_mul (-2)).add (h₂.const_mul (4*a))
  have h₁ := small p.1 hp.1 (hp.2.1.trans hp.2.2)
  have h₂ := small p.2 (hp.1.trans hp.2.1) hp.2.2
  constructor
  · simpa only [zero_div,zero_add] using! (h₁.div_const p.2).add_const 4
  · simpa only [zero_mul,sub_zero] using! h₂.sub (h₁.mul_const (p.1/p.2))

private lemma weight_limit {ι : Type*} {f : Filter ι} {v k : ι → ℝ} {l : ℝ} {p : Param}
    (hd : Tendsto (denom p) atTop (𝓝 4))
    (hv : Tendsto v f (𝓝 l)) (hk : Tendsto k f atTop) :
    Tendsto (fun i => weight p (v i) (k i)) f (𝓝 (limitWeight p l)) := by
  have hc : Continuous (normal p) := by
    unfold normal axisD gaussian
    fun_prop
  exact ((hc.tendsto l).comp hv).neg.div (hd.comp hk) (by norm_num)

private lemma adjusted_limit {p : Param} (hd : Tendsto (denom p) atTop (𝓝 4))
    (ht : Tendsto (drift p) atTop (𝓝 0)) (v : ℝ) :
    Tendsto (adjusted p v) atTop (𝓝 (tangent p v)) := by
  have hw := weight_limit hd (tendsto_const_nhds (x := v)) tendsto_id
  simpa only [mul_zero,add_zero] using!
    (tendsto_const_nhds (x := tangent p v)).add (hw.mul ht)

private lemma adjusted_continuous (p : Param) (K : ℝ) : Continuous (fun v => adjusted p v K) := by
  unfold adjusted tangent weight normal axisD gaussian
  fun_prop

private lemma square_adjusted (s v K : ℝ) (hs : s ≠ 0) : adjusted (square s) v K = 0 := by
  simp [adjusted, tangent, drift, square, div_self hs]

private def admissible (Ω : Set Param) (p : Param) (y : ℝ × ℝ) : Prop :=
  0 < y.1 ∧ y.1 < y.2 ∧ 0 < weight p y.1 y.2 ∧
    (adjusted p y.1 y.2 = 0 → uniqueMinOn (blend p y.1 (weight p y.1 y.2) y.2) Ω p)

/-- Uniformity in the two parameters lets us impose the last scalar
stationarity equation after the compactness argument. -/
private lemma eventually_admissible {Ω : Set Param} {p : Param} {l : ℝ}
    (hc : IsClosed Ω) (hs : Ω ⊆ domain) (hz : 0 < z p) (hb : p.2 ≠ 0)
    (hl : 0 < l) (hu : uniqueMinOn (gaussian l) (constrained Ω (z p)) p)
    (hn : normal p l < 0) (hcurv : bends p l) (hd : Tendsto (denom p) atTop (𝓝 4)) :
    ∀ᶠ y in 𝓝 l ×ˢ atTop, admissible Ω p y := by
  have hr : 0 < limitWeight p l := div_pos (neg_pos.mpr hn) (by norm_num)
  have hg := globalize hc hs hz hr hu (stationary p) (local_min hl hb hcurv hr)
  let F : Filter (ℝ × ℝ) := 𝓝 l ×ˢ atTop
  have hv : Tendsto Prod.fst F (𝓝 l) := tendsto_fst
  have hk : Tendsto Prod.snd F atTop := tendsto_snd
  have hw := weight_limit hd hv hk
  have hm := ((hv.prodMk_nhds hw).prodMk hk).eventually hg
  filter_upwards [hm, hv.eventually_const_lt hl, hw.eventually_const_lt hr,
    hv.eventually_lt_const (lt_add_one l), hk.eventually (eventually_gt_atTop (l+1)),
    (hd.comp hk).eventually_const_lt (by norm_num : (0 : ℝ) < 4)] with y hm' hv' hw' h₁ h₂ hd'
  exact ⟨hv', h₁.trans h₂, hw', fun hj => hm' (exact_stationary hb hd'.ne' hj)⟩

private lemma off_diagonal : OffDiagonalGaussianConstruction := by
  intro Ω hc hs p ha hab _ _ l hl hu hn ht hb₂ ht'
  have hb := ha.trans hab
  have hz : 0 < z p := mul_pos ha hb
  rw [product_normal p l hb.ne'] at hn
  rw [product_tangent p l hb.ne'] at ht
  rw [product_curvature p l hb.ne'] at hb₂
  have hcurv : bends p l := (div_pos_iff_of_pos_right (sq_pos_of_pos hb)).mp hb₂
  have hdT : 0 < deriv (tangent p) l := by
    rw [show tangent p = (fun x => deriv (productEnergy x (z p)) p.2) from
      funext fun x => (product_tangent p x hb.ne').symm]
    exact ht'
  obtain ⟨hd,hdrift⟩ := hard_limits (hs ((hu p).mpr rfl).1.1) hz
  have he := eventually_admissible hc hs hz hb.ne' hl hu hn hcurv hd
  obtain ⟨K₀,hK⟩ := eventually_atTop.mp (perturbed_root ht hdT (adjusted_continuous p)
    (adjusted_limit hd hdrift) (admissible Ω p) he)
  refine ⟨K₀, fun K h => ?_⟩
  obtain ⟨v, ⟨hv,hvK,hw,hm⟩,hj⟩ := hK K h.le
  exact ⟨v, weight p v K, hv,hvK,hw,hm hj⟩

private lemma diagonal : DiagonalGaussianConstruction := by
  intro Ω hc hs s hs' _ l hl hu hn hb₂
  have h := hs'.1
  have hz : z (square s) = s^2 := (sq s).symm
  rw [← hz] at hu
  rw [symmetric_normal h l] at hn
  rw [symmetric_curvature h l] at hb₂
  have hcurv : bends (square s) l := by
    dsimp [bends, square]
    linarith only [hb₂]
  have hzpos : 0 < z (square s) := mul_pos h h
  have hd := (hard_limits (hs ((hu _).mpr rfl).1.1) hzpos).1
  have he := eventually_admissible hc hs hzpos h.ne' hl hu hn hcurv hd
  obtain ⟨K₀,hK⟩ := eventually_atTop.mp he.curry.self_of_nhds
  refine ⟨K₀, fun K hK' => ?_⟩
  obtain ⟨_,hlK,hw,hm⟩ := hK K hK'.le
  refine ⟨weight (square s) l K, hw, hlK, ?_⟩
  rw [← hz]
  exact hm (square_adjusted s l K h.ne')

end A12

/-- R24a and R24b. Both constructions hold on any closed subdomain
containing the constrained minimizer. -/
theorem a12 : a12Spec := ⟨A12.off_diagonal, A12.diagonal⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain

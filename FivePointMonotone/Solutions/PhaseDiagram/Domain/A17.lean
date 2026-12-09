import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import FivePointMonotone.Solutions.Foundation.F1
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology ContDiff
open Set Filter

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain

noncomputable section

namespace A17

private lemma abs_depth_lt_one {p : Param} (hp : triangle p) :
    |p.1| < 1 ∧ |p.2| < 1 := by
  rcases hp with ⟨ha, hab, hb⟩
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

/-- Restriction does not destroy a retained global minimizer. -/
theorem restrict_realizable {Ω : Set Param} (hΩ : Ω ⊆ domain) {p : Param}
    (hp : p ∈ realizable) (hpΩ : p ∈ Ω) : p ∈ restrictedRealizable Ω := by
  rcases hp with ⟨hpD, V, hV, hp⟩
  refine ⟨V, hV, hpΩ, ?_⟩
  intro q hq
  have hqD := hΩ hq
  obtain ⟨hpa, hpb⟩ := abs_depth_lt_one hpD
  obtain ⟨hqa, hqb⟩ := abs_depth_lt_one hqD
  have hcompare := hp.2 (depthConfig q.1 q.2)
    (FivePointMonotone.Solutions.Foundation.f1.depthValid _ _ hqa hqb)
  rw [FivePointMonotone.Solutions.Foundation.f1.depthEnergy_eq _ _ _ hpa.le hpb.le,
    FivePointMonotone.Solutions.Foundation.f1.depthEnergy_eq _ _ _ hqa.le hqb.le] at hcompare
  exact hcompare

/-- A retained relative neighborhood transfers the off-diagonal closure as well. -/
theorem restrict_closure {Ω : Set Param} (hΩ : Ω ⊆ domain) {p : Param}
    (hp : p ∈ closure (realizable ∩ offDiagonal))
    (hint : relativeInterior Ω p) : p ∈ offDiagonalClosure Ω := by
  obtain ⟨U, hU, hpU, hUΩ⟩ := hint
  apply closure_mono (s := U ∩ (realizable ∩ offDiagonal)) ?_ (hU.inter_closure ⟨hpU, hp⟩)
  intro q hq
  exact ⟨restrict_realizable hΩ hq.2.1 (hUΩ ⟨hq.2.1.1, hq.1⟩), hq.2.2⟩

/-- The already-realizable range strictly below the diagonal threshold needs
only restriction and a retained neighborhood, not the perturbation argument. -/
theorem low_depth {s l t m : ℝ} {A L : ℝ → ℝ} {lT : ℝ}
    (hexact : exactDomainAt s l t m A L lT) {Ω : Set Param} (hΩ : Ω ⊆ domain)
    {x : ℝ} (hx : x ∈ Ioo 0 t) (hint : relativeInterior Ω (square x)) :
    square x ∈ restrictedRealizable Ω ∩ offDiagonalClosure Ω := by
  rcases hexact with ⟨_, _, hs, ht, _, _, hregion, _, _, _, _, hisolated⟩
  have hts : t < s := by
    have hsl := hs.1.1
    have htu := ht.1.2
    norm_num at hsl htu
    linarith
  have hreal : square x ∈ realizable := by
    rw [hregion]
    exact Or.inl (Or.inr ⟨x, ⟨hx.1, (hx.2.trans hts).le⟩, rfl⟩)
  have hcl : square x ∈ closure (realizable ∩ offDiagonal) := by
    by_contra hn
    have hdiff : square x ∈ (realizable ∩ Set.range square) \
        closure (realizable ∩ offDiagonal) := ⟨⟨hreal, ⟨x, rfl⟩⟩, hn⟩
    rw [hisolated] at hdiff
    obtain ⟨y, hy, heq⟩ := hdiff
    have hyx : y = x := congrArg Prod.fst heq
    exact (not_lt_of_ge (hyx ▸ hy.1.le)) hx.2
  have hpΩ : square x ∈ Ω := by
    obtain ⟨U, _, hpU, hUΩ⟩ := hint
    exact hUΩ ⟨hreal.1, hpU⟩
  exact ⟨restrict_realizable hΩ hreal hpΩ, restrict_closure hΩ hcl hint⟩

/-- Strict nesting makes every retained lower-product competitor strictly
worse than the square at an intermediate depth. -/
theorem lower_product_gap (hnest : StrictNesting)
    {t m s₀ l₀ : ℝ} {K : ℝ → ℝ}
    (ht : diagonalCritical t m) (hs₀ : stableCritical s₀ l₀)
    (hK : softDiagonalProfile K) {x e : ℝ}
    (htx : t ≤ x) (hxe : x < e) (hes₀ : e ≤ s₀)
    {Ω : Set Param} (hΩ : Ω ⊆ domain \ softDeletion K e)
    {p : Param} (hp : p ∈ Ω) (hz : z p < x^2) :
    0 < diagonalGap (K x) x p := by
  have hpD := (hΩ hp).1
  have hpnot := (hΩ hp).2
  by_contra hgap
  exact hpnot ((hnest t m s₀ l₀ K ht hs₀ hK x e htx hxe hes₀).1
    p hpD hz (le_of_not_gt hgap))

/-- At a diagonal soft root the Gaussian shape theorem identifies the
unique minimizer on the equal-product fiber. -/
theorem diagonal_fiber (hshape : GaussianShape) {K : ℝ → ℝ}
    (hK : softDiagonalProfile K) {x : ℝ} (hx : x ∈ Ioc 0 (158/1000)) :
    uniqueMinOn (gaussian (K x)) (fiber (x^2)) (square x) := by
  obtain ⟨hKpos, hKroot, _, _⟩ := hK.2 x hx
  obtain ⟨c, hc, _, _, _, hroots, _, hfiber, _⟩ := hshape (K x) hKpos
  have hxhalf : x ∈ Ioo 0 (1/2 : ℝ) := ⟨hx.1, by linarith [hx.2]⟩
  have hxc : x = c := (hroots x hxhalf).mp hKroot
  have hxquarter : x^2 ≤ (1/4 : ℝ) := by nlinarith [hxhalf.1, hxhalf.2]
  have hmin := hfiber (x^2) ⟨by rw [hxc], hxquarter⟩
  simpa only [Real.sqrt_sq hx.1.le] using hmin

/-- Strict lower-product comparison and fiber uniqueness give uniqueness on
the full retained product sublevel set. -/
theorem constrained_square (hshape : GaussianShape) (hnest : StrictNesting)
    {t m s₀ l₀ : ℝ} {K : ℝ → ℝ}
    (ht : diagonalCritical t m) (hs₀ : stableCritical s₀ l₀)
    (hK : softDiagonalProfile K) {x e : ℝ}
    (hx : 0 < x) (htx : t ≤ x) (hxe : x < e) (hes₀ : e ≤ s₀)
    {Ω : Set Param} (hΩ : Ω ⊆ domain \ softDeletion K e)
    (hint : relativeInterior Ω (square x)) :
    uniqueMinOn (gaussian (K x)) (constrained Ω (x^2)) (square x) := by
  have hxupper : x < (158/1000 : ℝ) := by
    have hsbound := hs₀.1.2
    norm_num at hsbound
    linarith
  have hxhalf : x < (1/2 : ℝ) := by linarith
  have hsqD : square x ∈ domain := ⟨hx.le, le_rfl, hxhalf.le⟩
  have hsqΩ : square x ∈ Ω := by
    obtain ⟨U, _, hpU, hUΩ⟩ := hint
    exact hUΩ ⟨hsqD, hpU⟩
  have hsqz : z (square x) = x^2 := by simp [z, square, pow_two]
  have hfiber := diagonal_fiber hshape hK ⟨hx, hxupper.le⟩
  have hsqfiber : isMinOn (gaussian (K x)) (fiber (x^2)) (square x) :=
    (hfiber (square x)).mpr rfl
  have hsqmin : isMinOn (gaussian (K x)) (constrained Ω (x^2)) (square x) := by
    refine ⟨⟨hsqΩ, hsqz.le⟩, ?_⟩
    intro q hq
    rcases lt_or_eq_of_le (show z q ≤ x^2 from hq.2) with hlt | heq
    · have hgap := lower_product_gap hnest ht hs₀ hK htx hxe hes₀ hΩ hq.1 hlt
      exact (sub_pos.mp hgap).le
    · exact hsqfiber.2 q ⟨(hΩ hq.1).1, heq⟩
  intro q
  constructor
  · intro hqmin
    have hq := hqmin.1
    rcases lt_or_eq_of_le (show z q ≤ x^2 from hq.2) with hlt | heq
    · have hgap := lower_product_gap hnest ht hs₀ hK htx hxe hes₀ hΩ hq.1 hlt
      have hle := hqmin.2 (square x) hsqmin.1
      exact False.elim ((not_lt_of_ge hle) (sub_pos.mp hgap))
    · apply (hfiber q).mp
      refine ⟨⟨(hΩ hq.1).1, heq⟩, ?_⟩
      intro r hr
      exact (hqmin.2 (square x) hsqmin.1).trans (hsqfiber.2 r hr)
  · intro hq
    simpa only [hq] using hsqmin

/-- The ordered depth triangle is compact; a closed retained domain and its
product sublevel sets are therefore compact as well. -/
theorem compact_domain : IsCompact domain := by
  have hc : IsClosed domain := by
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  apply (isCompact_Icc : IsCompact (Icc ((0 : ℝ), (0 : ℝ)) (1/2, 1/2))).of_isClosed_subset hc
  intro p hp
  rcases hp with ⟨ha, hab, hb⟩
  exact ⟨⟨ha, ha.trans hab⟩, ⟨hab.trans hb, hb⟩⟩

theorem compact_constrained {Ω : Set Param} (hclosed : IsClosed Ω)
    (hΩ : Ω ⊆ domain) (u : ℝ) : IsCompact (constrained Ω u) := by
  exact (compact_domain.of_isClosed_subset hclosed hΩ).inter_right
    (isClosed_le (continuous_fst.mul continuous_snd) continuous_const)

theorem continuous_energy : Continuous (fun q : ℝ × Param => energyAt q.1 q.2) := by
  unfold energyAt familyEnergy Foundation.depthEnergy gaussian
  fun_prop

/-- A compact-set version of stability of an isolated global minimizer.
Every competitor that beats the old trial point is localized, uniformly in
the Gaussian exponent. This is the concentration step of U1. -/
theorem minimizer_concentration {C U : Set Param} (hC : IsCompact C)
    {l : ℝ} {p : Param} (hmin : uniqueMinOn (gaussian l) C p)
    (hU : IsOpen U) (hpU : p ∈ U) :
    ∀ᶠ v in 𝓝 l, ∀ q ∈ C,
      energyAt v q ≤ energyAt v p → q ∈ U := by
  have hpmin : isMinOn (gaussian l) C p := (hmin p).mpr rfl
  have hstrict : ∀ q ∈ C \ U, energyAt l p < energyAt l q := by
    intro q hq
    by_contra hlt
    have heq : energyAt l q = energyAt l p :=
      le_antisymm (le_of_not_gt hlt) (hpmin.2 q hq.1)
    have hqmin : isMinOn (gaussian l) C q := by
      refine ⟨hq.1, ?_⟩
      intro r hr
      change energyAt l q ≤ energyAt l r
      rw [heq]
      exact hpmin.2 r hr
    apply hq.2
    rw [(hmin q).mp hqmin]
    exact hpU
  have hevent : ∀ᶠ v in 𝓝 l, ∀ q ∈ C \ U, energyAt v p < energyAt v q := by
    apply (hC.diff hU).eventually_forall_of_forall_eventually
    intro q hq
    exact (continuous_energy.comp (continuous_fst.prodMk continuous_const)).continuousAt.eventually_lt
      continuous_energy.continuousAt (hstrict q hq)
  filter_upwards [hevent] with v hv q hq hqp
  by_contra hqU
  exact (not_lt_of_ge hqp) (hv q ⟨hq, hqU⟩)

/-- Positive finite exponential mixtures give physical half-line potentials.
The derivative-sign check is explicit and includes nonconstancy. -/
theorem positive_two_exponentials {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Foundation.PositiveHalfline
      (fun r => a * Real.exp (-c * r) + b * Real.exp (-d * r)) := by
  refine ⟨by fun_prop, ?_, ?_⟩
  · intro n r _
    rw [← iteratedDeriv_eq_iterate]
    rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_exp_const_mul, iteratedDeriv_exp_const_mul]
    have hp (u : ℝ) : (-1 : ℝ)^n * (-u)^n = u^n := by
      rw [← mul_pow]
      simp
    have heq : (-1 : ℝ)^n *
        (a * ((-c)^n * Real.exp (-c*r)) + b * ((-d)^n * Real.exp (-d*r))) =
        a * c^n * Real.exp (-c*r) + b * d^n * Real.exp (-d*r) := by
      calc
        _ = a * ((-1 : ℝ)^n * (-c)^n) * Real.exp (-c*r) +
            b * ((-1 : ℝ)^n * (-d)^n) * Real.exp (-d*r) := by ring
        _ = _ := by rw [hp, hp]
    rw [heq]
    positivity
  · refine ⟨1, 2, by norm_num, by norm_num, ne_of_gt ?_⟩
    apply add_lt_add
    · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) ha
    · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hb

/-- Convert the exact finite Gaussian output of A12 into the physical
potential required by `restrictedRealizable`. -/
theorem gaussian_mixture_realizable {Ω : Set Param} {p : Param} {l K u r : ℝ}
    (hl : 0 < l) (hK : 0 < K) (hu : 0 < u)
    (hmin : uniqueMinOn (fun t => gaussian l t + u / K * gaussian K (t-r)) Ω p) :
    p ∈ restrictedRealizable Ω := by
  let V := fun x : ℝ =>
    Real.exp l * Real.exp (-(l/2) * x) +
      (u/K * Real.exp (K*(1-r))) * Real.exp (-(K/2)*x)
  have hV : Foundation.PositiveHalfline V := by
    apply positive_two_exponentials (Real.exp_pos _)
      (mul_pos (div_pos hu hK) (Real.exp_pos _)) <;> positivity
  have hpull : pullbackPotential V =
      (fun t => gaussian l t + u / K * gaussian K (t-r)) := by
    funext t
    dsimp [pullbackPotential, V, gaussian]
    rw [← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 1
    · congr 1; ring
    · congr 1
      congr 1; ring
  refine ⟨V, hV, ?_⟩
  rw [hpull]
  exact (hmin p).mpr rfl

/-- A simultaneous radial scaling preserves the order of the two depths. -/
def scaleParam (v : ℝ) (p : Param) : Param := ((1+v)*p.1, (1+v)*p.2)

def scaleSlope (l : ℝ) (p : Param) : ℝ :=
  -2*l*p.1*gaussian l (-p.1) - 2*l*p.2*gaussian l (-p.2) +
    8*l*p.1*p.2*gaussian l (p.1*p.2) +
    4*l*p.1^2*gaussian l (2*p.1^2-1) +
    4*l*p.2^2*gaussian l (2*p.2^2-1)

theorem scale_hasDerivAt (l : ℝ) (p : Param) :
    HasDerivAt (fun v => energyAt l (scaleParam v p)) (scaleSlope l p) 0 := by
  have ha : HasDerivAt (fun v : ℝ => (1+v)*p.1) p.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const p.1
  have hb : HasDerivAt (fun v : ℝ => (1+v)*p.2) p.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const p.2
  have hsum := (((((ha.neg.const_mul l).exp.const_mul 2).add
    ((hb.neg.const_mul l).exp.const_mul 2)).add
    (((ha.mul hb).const_mul l).exp.const_mul 4)).add
    ((((ha.pow 2).const_mul 2).sub_const 1).const_mul l).exp).add
    ((((hb.pow 2).const_mul 2).sub_const 1).const_mul l).exp
  convert hsum using 1
  · rfl
  · dsimp [gaussian, scaleSlope]
    ring

theorem continuous_scaleSlope : Continuous (fun q : ℝ × Param => scaleSlope q.1 q.2) := by
  unfold scaleSlope gaussian
  fun_prop

theorem scaleSlope_square (l x : ℝ) : scaleSlope l (square x) = -4*l*x*radial x l := by
  unfold scaleSlope square radial
  dsimp
  rw [show x*x = x^2 by ring]
  ring

/-- A radial interior minimizer cannot have negative scale derivative. -/
theorem scaleSlope_eq_zero_of_lower_product {Ω : Set Param} {p : Param} {l u : ℝ}
    (hΩ : Ω ⊆ domain) (hp : isMinOn (gaussian l) (constrained Ω u) p)
    (hint : relativeInterior Ω p) (hb : p.2 < 1/2) (hz : z p < u) :
    scaleSlope l p = 0 := by
  obtain ⟨U, hU, hpU, hUΩ⟩ := hint
  have hpD := hΩ hp.1.1
  have hcurve : Tendsto (fun v : ℝ => scaleParam v p) (𝓝 0) (𝓝 p) := by
    have hc : Continuous (fun v : ℝ => scaleParam v p) := by unfold scaleParam; fun_prop
    simpa [ContinuousAt, scaleParam] using hc.continuousAt (x := 0)
  have hmemU : ∀ᶠ v in 𝓝 (0 : ℝ), scaleParam v p ∈ U :=
    hcurve.eventually (hU.mem_nhds hpU)
  have hpos : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1+v := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with v hv
    change -1 < v at hv
    linarith
  have hupper : ∀ᶠ v in 𝓝 (0 : ℝ), (scaleParam v p).2 < 1/2 :=
    hcurve.snd_nhds.eventually_lt continuousAt_const hb
  have hprod : ∀ᶠ v in 𝓝 (0 : ℝ), z (scaleParam v p) < u :=
    ((continuous_fst.mul continuous_snd).continuousAt.tendsto.comp hcurve).eventually_lt
      continuousAt_const hz
  have hlocal : IsLocalMin (fun v => energyAt l (scaleParam v p)) 0 := by
    filter_upwards [hmemU, hpos, hupper, hprod] with v hvU hvpos hvb hvz
    have hvD : scaleParam v p ∈ domain :=
      ⟨mul_nonneg hvpos.le hpD.1, mul_le_mul_of_nonneg_left hpD.2.1 hvpos.le, hvb.le⟩
    have hcomp := hp.2 (scaleParam v p) ⟨hUΩ ⟨hvD, hvU⟩, hvz.le⟩
    simpa only [energyAt, scaleParam, add_zero, one_mul, Prod.eta] using hcomp
  exact hlocal.hasDerivAt_eq_zero (scale_hasDerivAt l p)

/-- For all nearby exponents, every constrained minimizer lies on the
outer product fiber. Negative radial derivative excludes interior products;
the localization is uniform across all minimizers, not a chosen sequence. -/
theorem nearby_minimizers_on_fiber {Ω : Set Param} (hclosed : IsClosed Ω)
    (hΩ : Ω ⊆ domain) {x l : ℝ} (hx : x ∈ Ioo 0 (1/2 : ℝ))
    (hint : relativeInterior Ω (square x))
    (hmin : uniqueMinOn (gaussian l) (constrained Ω (x^2)) (square x))
    (hscale : scaleSlope l (square x) < 0) :
    ∀ᶠ v in 𝓝 l, ∀ q,
      isMinOn (gaussian v) (constrained Ω (x^2)) q → z q = x^2 := by
  obtain ⟨U, hU, hpU, hUΩ⟩ := hint
  have hnegOpen : IsOpen {q : ℝ × Param | scaleSlope q.1 q.2 < 0} :=
    isOpen_lt continuous_scaleSlope continuous_const
  obtain ⟨V, W, hV, hW, hlV, hpW, hVW⟩ :=
    isOpen_prod_iff.mp hnegOpen l (square x) hscale
  let B : Set Param := U ∩ W ∩ {q : Param | q.2 < 1/2}
  have hB : IsOpen B := (hU.inter hW).inter (isOpen_lt continuous_snd continuous_const)
  have hpB : square x ∈ B := ⟨⟨hpU, hpW⟩, hx.2⟩
  have hlocal : ∀ᶠ v in 𝓝 l, ∀ q ∈ constrained Ω (x^2),
      energyAt v q ≤ energyAt v (square x) → q ∈ B :=
    minimizer_concentration (compact_constrained hclosed hΩ (x^2)) hmin hB hpB
  filter_upwards [hV.mem_nhds hlV, hlocal] with v hv hvlocal q hq
  have hsqmem : square x ∈ constrained Ω (x^2) := ((hmin (square x)).mpr rfl).1
  have hqB : q ∈ B := hvlocal q hq.1 (hq.2 _ hsqmem)
  apply le_antisymm (show z q ≤ x^2 from hq.1.2)
  by_contra hlt
  have hqhint : relativeInterior Ω q := ⟨U, hU, hqB.1.1, hUΩ⟩
  have hzero := scaleSlope_eq_zero_of_lower_product hΩ hq hqhint hqB.2
    (lt_of_not_ge hlt)
  have hnegative := hVW (show (v,q) ∈ V ×ˢ W from ⟨hv, hqB.1.2⟩)
  change scaleSlope v q < 0 at hnegative
  linarith

/-- If every constrained minimizer is on a fiber, a retained unique fiber
minimizer is also the unique constrained minimizer. -/
theorem fiber_unique_lifts {Ω : Set Param} (hclosed : IsClosed Ω)
    (hΩ : Ω ⊆ domain) {l u : ℝ} {p : Param}
    (hpΩ : p ∈ Ω) (hpu : z p = u)
    (hfiber : uniqueMinOn (gaussian l) (fiber u) p)
    (hboundary : ∀ q, isMinOn (gaussian l) (constrained Ω u) q → z q = u) :
    uniqueMinOn (gaussian l) (constrained Ω u) p := by
  have hpC : p ∈ constrained Ω u := ⟨hpΩ, hpu.le⟩
  have hcont : Continuous (energyAt l) := by
    unfold energyAt familyEnergy Foundation.depthEnergy gaussian
    fun_prop
  obtain ⟨q, hqC, hqmin⟩ := (compact_constrained hclosed hΩ u).exists_isMinOn
    ⟨p, hpC⟩ hcont.continuousOn
  have hqmin' : isMinOn (gaussian l) (constrained Ω u) q := ⟨hqC, hqmin⟩
  have hqF : q ∈ fiber u := ⟨hΩ hqC.1, hboundary q hqmin'⟩
  have hpminF := (hfiber p).mpr rfl
  have hpminC : isMinOn (gaussian l) (constrained Ω u) p :=
    ⟨hpC, fun r hr => (hpminF.2 q hqF).trans (hqmin hr)⟩
  intro r
  constructor
  · intro hr
    apply (hfiber r).mp
    refine ⟨⟨hΩ hr.1.1, hboundary r hr⟩, ?_⟩
    intro y hy
    exact (hr.2 p hpC).trans (hpminF.2 y hy)
  · intro hr
    simpa only [hr] using hpminC

/-- The derivative identity underlying the Gaussian shape theorem. -/
theorem h_hasDerivAt (l x : ℝ) : HasDerivAt (h l) (-(k l x)) x := by
  have hi := hasDerivAt_id x
  have hsum := (hi.mul ((hi.neg.const_mul l).exp)).sub
    (((hi.pow 2).const_mul 2).mul ((((hi.pow 2).const_mul 2).sub_const 1).const_mul l).exp)
  convert hsum using 1
  · rfl
  · dsimp [k, gaussian]
    ring

/-- The sign of k locates the critical depth, using the monotone branches
rather than a separate unregistered sign theorem. -/
theorem critical_depth_sides {l c x : ℝ} (_hc : c ∈ Ioo 0 (1/2 : ℝ))
    (hroot : k l c = 0) (hinc : StrictMonoOn (h l) (Ioo 0 c))
    (hdec : StrictAntiOn (h l) (Ioo c (1/2))) (hx : x ∈ Ioo 0 (1/2 : ℝ)) :
    (k l x < 0 → x < c) ∧ (0 < k l x → c < x) := by
  constructor
  · intro hneg
    by_contra hn
    rcases eq_or_lt_of_le (le_of_not_gt hn) with heq | hcx
    · rw [← heq, hroot] at hneg
      exact lt_irrefl _ hneg
    · have hd := hdec.antitoneOn.derivWithin_nonpos (x := x)
      rw [derivWithin_of_isOpen isOpen_Ioo ⟨hcx, hx.2⟩, (h_hasDerivAt l x).deriv] at hd
      linarith
  · intro hpos
    by_contra hn
    rcases eq_or_lt_of_le (le_of_not_gt hn) with heq | hxc
    · rw [heq, hroot] at hpos
      exact lt_irrefl _ hpos
    · have hd := hinc.monotoneOn.derivWithin_nonneg (x := x)
      rw [derivWithin_of_isOpen isOpen_Ioo ⟨hx.1, hxc⟩, (h_hasDerivAt l x).deriv] at hd
      linarith

/-- Positive exponent derivative gives the two strict signs near the soft
root. Only a one-dimensional derivative limit is needed. -/
theorem soft_root_sides {K : ℝ → ℝ} (hK : softDiagonalProfile K)
    {x : ℝ} (hx : x ∈ Ioc 0 (158/1000 : ℝ)) :
    ∀ᶠ l in 𝓝 (K x),
      (l < K x → k l x < 0) ∧ (K x < l → 0 < k l x) := by
  classical
  obtain ⟨_, hk0, hderpos, _⟩ := hK.2 x hx
  have hdiff : DifferentiableAt ℝ (fun l => k l x) (K x) := by
    unfold k gaussian
    fun_prop
  have hcont := hdiff.hasDerivAt.continuousAt_div
  have hupdate :
      (Function.update (fun l => (k l x-k (K x) x)/(l-K x)) (K x)
        (deriv (fun l => k l x) (K x))) (K x) > 0 := by
    simpa using hderpos
  have hev := hcont.eventually_const_lt hupdate
  filter_upwards [hev] with l hl
  constructor
  · intro hlt
    rw [Function.update_of_ne hlt.ne, hk0, sub_zero] at hl
    exact (div_pos_iff.mp hl).resolve_left (fun h => (not_lt_of_ge (sub_neg.mpr hlt).le) h.2) |>.1
  · intro hlt
    rw [Function.update_of_ne hlt.ne', hk0, sub_zero] at hl
    exact (div_pos_iff.mp hl).resolve_right (fun h => (not_lt_of_ge (sub_pos.mpr hlt).le) h.2) |>.1

/-- Below the critical soft exponent the fixed-product minimizer is
non-diagonal, with the positive tangential curvature supplied by A09. -/
theorem negative_k_fiber (hshape : GaussianShape) {l x : ℝ} (hl : 0 < l)
    (hx : x ∈ Ioo 0 (1/2 : ℝ)) (hk : k l x < 0) :
    ∃ p : Param, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1/2 ∧ z p = x^2 ∧
      kernel l p = 0 ∧ uniqueMinOn (gaussian l) (fiber (x^2)) p ∧
      0 < deriv (deriv (productEnergy l (x^2))) p.2 := by
  obtain ⟨c, hc, hkc, hinc, hdec, _, _, _, a, _, _, _, _, _, hbranch, hcover⟩ := hshape l hl
  have hxc : x < c := (critical_depth_sides hc hkc hinc hdec hx).1 hk
  have hx2 : x^2 ∈ Ioo 0 (c^2) := ⟨sq_pos_of_pos hx.1, by nlinarith [mul_pos (sub_pos.mpr hxc) (add_pos hc.1 hx.1)]⟩
  obtain ⟨b, hb, hab⟩ := hcover (x^2) hx2
  obtain ⟨ha, hac, hequal, hmin, _, _, hcurve⟩ := hbranch b hb
  have hablt : a b < b := hac.trans hb.1
  refine ⟨(a b,b), ha, hablt, hb.2, hab, ?_, ?_, ?_⟩
  · simp [kernel, hablt.ne, hequal]
  · simpa only [hab] using hmin
  · simpa only [hab] using hcurve

/-- Above the critical soft exponent the square is the unique fiber minimizer. -/
theorem positive_k_fiber (hshape : GaussianShape) {l x : ℝ} (hl : 0 < l)
    (hx : x ∈ Ioo 0 (1/2 : ℝ)) (hk : 0 < k l x) :
    uniqueMinOn (gaussian l) (fiber (x^2)) (square x) := by
  obtain ⟨c, hc, hkc, hinc, hdec, _, _, hfiber, _⟩ := hshape l hl
  have hcx : c < x := (critical_depth_sides hc hkc hinc hdec hx).2 hk
  have hx2 : x^2 ∈ Icc (c^2) (1/4 : ℝ) := by
    constructor <;> nlinarith [hx.1, hx.2, hc.1]
  simpa only [Real.sqrt_sq hx.1.le] using hfiber (x^2) hx2

/-- Root uniqueness from A09 identifies the supplied exponent with the
positive simple soft root, so its exponent derivative is positive. -/
theorem soft_kernel_derivative (hsoft : SoftIndexTheory) {p : Param}
    (hp : p ∈ softIndexDomain) {l : ℝ} (hl : 0 < l) (hk : kernel l p = 0) :
    0 < deriv (fun v => kernel v p) l := by
  obtain ⟨L, hL, _⟩ := hsoft
  obtain ⟨_, _, hder, hroots, _⟩ := hL p hp
  have heq : l = L p := ((hroots l hl).1).mp hk
  simpa only [heq] using hder

/-- Radial derivative in the product/deeper-depth coordinates. -/
theorem product_u_hasDerivAt (l u b : ℝ) (hb : b ≠ 0) :
    HasDerivAt (fun v => productEnergy l v b)
      (2*l/b * (-gaussian l (-(u/b)) + 2*b*gaussian l u +
        2*(u/b)*gaussian l (2*(u/b)^2-1))) u := by
  have hi := hasDerivAt_id u
  have ha : HasDerivAt (fun v : ℝ => v/b) (1/b) u := hi.div_const b
  have hsum := (((((ha.neg.const_mul l).exp.const_mul 2).add
    (hasDerivAt_const u (2*gaussian l (-b)))).add
    ((hi.const_mul l).exp.const_mul 4)).add
    ((((ha.pow 2).const_mul 2).sub_const 1).const_mul l).exp).add
    (hasDerivAt_const u (gaussian l (2*b^2-1)))
  convert hsum using 1
  · funext v
    simp only [productEnergy, energyAt, familyEnergy, Foundation.depthEnergy,
      gaussian, Pi.add_apply, Pi.neg_apply, Pi.pow_apply, id_eq, div_mul_cancel₀ _ hb]
  · dsimp [gaussian]
    field_simp
    ring

/-- Tangential derivative in product/deeper-depth coordinates. -/
theorem product_b_hasDerivAt (l u b : ℝ) (hb : b ≠ 0) :
    HasDerivAt (productEnergy l u) (2*l/b*(h l (u/b)-h l b)) b := by
  have hi := hasDerivAt_id b
  have ha : HasDerivAt (fun v : ℝ => u/v) (-u/b^2) b := by
    simpa only [zero_mul, mul_one, zero_sub, id_eq] using (hasDerivAt_const b u).fun_div hi hb
  have hsum := (((((ha.neg.const_mul l).exp.const_mul 2).add
    ((hi.neg.const_mul l).exp.const_mul 2)).add
    (((ha.mul hi).const_mul l).exp.const_mul 4)).add
    ((((ha.pow 2).const_mul 2).sub_const 1).const_mul l).exp).add
    ((((hi.pow 2).const_mul 2).sub_const 1).const_mul l).exp
  convert hsum using 1
  · rfl
  · dsimp [h, gaussian]
    field_simp
    ring

theorem product_b_deriv_kernel (l : ℝ) {p : Param} (hb : p.2 ≠ 0)
    (hab : p.1 ≠ p.2) :
    deriv (productEnergy l (z p)) p.2 = 2*l*(p.2-p.1)/p.2 * kernel l p := by
  rw [(product_b_hasDerivAt l (z p) p.2 hb).deriv]
  simp only [z, mul_div_cancel_right₀ _ hb, kernel, ite_eq_right hab]
  field_simp

/-- Positive soft-kernel derivative gives the exponent/tangential
transversality required by the off-diagonal construction. -/
theorem product_b_exponent_positive (hsoft : SoftIndexTheory) {l : ℝ} {p : Param}
    (hp : p ∈ softIndexDomain) (hl : 0 < l) (hk : kernel l p = 0) :
    0 < deriv (fun v => deriv (productEnergy v (z p)) p.2) l := by
  have hb : 0 < p.2 := hp.1.trans hp.2.1
  have hab := hp.2.1.ne
  have heq : (fun v => deriv (productEnergy v (z p)) p.2) =
      (fun v => 2*v*(p.2-p.1)/p.2 * kernel v p) := by
    funext v
    exact product_b_deriv_kernel v hb.ne' hab
  rw [heq]
  have hdiff : DifferentiableAt ℝ (fun v => kernel v p) l := by
    simp only [kernel, ite_eq_right hab, h, gaussian]
    fun_prop
  have hcoef : HasDerivAt (fun v : ℝ => 2*v*(p.2-p.1)/p.2)
      (2*(p.2-p.1)/p.2) l := by
    convert (((hasDerivAt_id l).const_mul 2).mul_const (p.2-p.1)).div_const p.2 using 1
    · rfl
    · ring
  rw [(hcoef.fun_mul hdiff.hasDerivAt).deriv, hk, mul_zero, zero_add]
  exact mul_pos (div_pos (mul_pos (mul_pos (by norm_num) hl) (sub_pos.mpr hp.2.1)) hb)
    (soft_kernel_derivative hsoft hp hl hk)

/-- At a tangential root the negative radial-flow derivative is exactly
negative product derivative, up to the positive factor 2ab. -/
theorem product_u_negative {l : ℝ} {p : Param} (ha : 0 < p.1) (hb : 0 < p.2)
    (hab : p.1 ≠ p.2) (hk : kernel l p = 0) (hslope : scaleSlope l p < 0) :
    deriv (fun u => productEnergy l u p.2) (z p) < 0 := by
  have hdiv : (h l p.1-h l p.2)/(p.2-p.1) = 0 := by
    simpa only [kernel, ite_eq_right hab] using hk
  have hheq : h l p.1-h l p.2 = 0 :=
    (div_eq_zero_iff.mp hdiv).resolve_right (sub_ne_zero.mpr hab.symm)
  rw [(product_u_hasDerivAt l (z p) p.2 hb.ne').deriv]
  have hidentity : scaleSlope l p = 2*z p *
      (2*l/p.2 * (-gaussian l (-(z p/p.2)) + 2*p.2*gaussian l (z p) +
        2*(z p/p.2)*gaussian l (2*(z p/p.2)^2-1))) + 2*l*(h l p.1-h l p.2) := by
    simp only [z, mul_div_cancel_right₀ _ hb.ne']
    unfold scaleSlope h
    field_simp
    ring
  rw [hheq, mul_zero, add_zero] at hidentity
  have hzpos : 0 < 2*z p := mul_pos (by norm_num) (mul_pos ha hb)
  have hnegprod := hidentity ▸ hslope
  by_contra hn
  exact (not_lt_of_ge (mul_nonneg hzpos.le (le_of_not_gt hn))) hnegprod

/-- Diagonal differentiation can be obtained from the already-checked
radial scaling, avoiding a second expansion of all energy terms. -/
theorem square_hasDerivAt (l x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t => energyAt l (square t)) (scaleSlope l (square x)/x) x := by
  have hg : HasDerivAt (fun t : ℝ => t/x-1) (1/x) x :=
    ((hasDerivAt_id x).div_const x).sub_const 1
  have hout : HasDerivAt (fun v => energyAt l (scaleParam v (square x)))
      (scaleSlope l (square x)) (x/x-1) := by
    simpa only [div_self hx, sub_self] using scale_hasDerivAt l (square x)
  have hcomp := hout.comp x hg
  convert hcomp using 1
  · funext t
    congr 1
    ext <;> dsimp [square, scaleParam] <;> field_simp <;> ring
  · ring

/-- The radial derivative in the reflection-symmetric product coordinates. -/
theorem symmetric_radial_deriv (l x : ℝ) (hx : 0 < x) :
    deriv (fun u => symmetricProductEnergy l u 0) (x^2) =
      scaleSlope l (square x)/(2*x^2) := by
  have hroot : Real.sqrt (x^2) = x := Real.sqrt_sq hx.le
  have hout := square_hasDerivAt l (Real.sqrt (x^2)) (by rw [hroot]; exact hx.ne')
  have hcomp := hout.comp (x^2) (Real.hasDerivAt_sqrt (sq_pos_of_pos hx).ne')
  have hder : HasDerivAt (fun u => symmetricProductEnergy l u 0)
      (scaleSlope l (square x)/(2*x^2)) (x^2) := by
    convert hcomp using 1
    · funext u
      simp only [symmetricProductEnergy, neg_zero, Real.exp_zero, mul_one, square, Function.comp_apply]
    · rw [hroot]
      field_simp
  exact hder.deriv

/-- The reflection-symmetric tangential Hessian has the stated k factor. -/
theorem symmetric_second_deriv (l x : ℝ) (hx : 0 < x) :
    deriv (deriv (symmetricProductEnergy l (x^2))) 0 = 4*l*x*k l x := by
  have hratio (v : ℝ) : x^2/(x*Real.exp v) = x*Real.exp (-v) := by
    rw [Real.exp_neg]
    field_simp
  have heq : symmetricProductEnergy l (x^2) =
      (fun v => productEnergy l (x^2) (x*Real.exp v)) := by
    funext v
    simp only [symmetricProductEnergy, Real.sqrt_sq hx.le, productEnergy, hratio]
  have hfirst : deriv (symmetricProductEnergy l (x^2)) =
      (fun v => 2*l*(h l (x*Real.exp (-v))-h l (x*Real.exp v))) := by
    funext v
    have hb : 0 < x*Real.exp v := mul_pos hx (Real.exp_pos _)
    have hcomp := (product_b_hasDerivAt l (x^2) (x*Real.exp v) hb.ne').comp v
      ((Real.hasDerivAt_exp v).const_mul x)
    have hd : HasDerivAt (fun v => productEnergy l (x^2) (x*Real.exp v))
        (2*l*(h l (x*Real.exp (-v))-h l (x*Real.exp v))) v := by
      convert hcomp using 1
      · rfl
      · rw [hratio]
        field_simp
    rw [heq]
    exact hd.deriv
  have ha0 : HasDerivAt (fun v : ℝ => x*Real.exp (-v)) (-x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp.const_mul x)
  have hb0 : HasDerivAt (fun v : ℝ => x*Real.exp v) x 0 := by
    simpa using (Real.hasDerivAt_exp (0 : ℝ)).const_mul x
  have hha := (h_hasDerivAt l (x*Real.exp (-(0 : ℝ)))).comp
    (h := fun v : ℝ => x*Real.exp (-v)) 0 ha0
  have hhb := (h_hasDerivAt l (x*Real.exp (0 : ℝ))).comp
    (h := fun v : ℝ => x*Real.exp v) 0 hb0
  have hs := (hha.fun_sub hhb).const_mul (2*l)
  have hsecond : HasDerivAt
      (fun v => 2*l*(h l (x*Real.exp (-v))-h l (x*Real.exp v))) (4*l*x*k l x) 0 := by
    convert hs using 1
    · rfl
    · simp only [neg_zero, Real.exp_zero, mul_one]
      ring
  rw [hfirst]
  exact hsecond.deriv

/-- Apply the finite off-diagonal construction after checking its analytic
inputs from the Gaussian shape and soft-index theories. -/
theorem off_diagonal_construction (hconstruction : a12Spec) (hsoft : SoftIndexTheory)
    {Ω : Set Param} (hclosed : IsClosed Ω) (hΩ : Ω ⊆ domain) {p : Param}
    (hp : p ∈ softIndexDomain) (hb : p.2 < 1/2)
    (hint : relativeInterior Ω p) {l : ℝ} (hl : 0 < l)
    (hmin : uniqueMinOn (gaussian l) (constrained Ω (z p)) p)
    (hk : kernel l p = 0) (hscale : scaleSlope l p < 0)
    (hcurv : 0 < deriv (deriv (productEnergy l (z p))) p.2) :
    p ∈ restrictedRealizable Ω := by
  have hp2 : 0 < p.2 := hp.1.trans hp.2.1
  have hrad := product_u_negative hp.1 hp2 hp.2.1.ne hk hscale
  have htan : deriv (productEnergy l (z p)) p.2 = 0 := by
    rw [product_b_deriv_kernel l hp2.ne' hp.2.1.ne, hk, mul_zero]
  obtain ⟨K₀, hK₀⟩ := hconstruction.1 Ω hclosed hΩ p hp.1 hp.2.1 hb hint l hl
    hmin hrad htan hcurv (product_b_exponent_positive hsoft hp hl hk)
  obtain ⟨v, u, hv, hvK, hu, hresult⟩ := hK₀ (K₀+1) (by linarith)
  exact gaussian_mixture_realizable hv (hv.trans hvK) hu hresult

/-- Apply the reflected diagonal construction at a nearby exponent above
the soft root. -/
theorem square_construction (hconstruction : a12Spec)
    {Ω : Set Param} (hclosed : IsClosed Ω) (hΩ : Ω ⊆ domain) {x : ℝ}
    (hx : x ∈ Ioo 0 (1/2 : ℝ)) (hint : relativeInterior Ω (square x))
    {l : ℝ} (hl : 0 < l)
    (hmin : uniqueMinOn (gaussian l) (constrained Ω (x^2)) (square x))
    (hk : 0 < k l x) (hscale : scaleSlope l (square x) < 0) :
    square x ∈ restrictedRealizable Ω := by
  have hrad : deriv (fun u => symmetricProductEnergy l u 0) (x^2) < 0 := by
    rw [symmetric_radial_deriv l x hx.1]
    exact div_neg_of_neg_of_pos hscale (mul_pos (by norm_num) (sq_pos_of_pos hx.1))
  have hcurv : 0 < deriv (deriv (symmetricProductEnergy l (x^2))) 0 := by
    rw [symmetric_second_deriv l x hx.1]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hl) hx.1) hk
  obtain ⟨K₀, hK₀⟩ := hconstruction.2 Ω hclosed hΩ x hx hint l hl hmin hrad hcurv
  obtain ⟨u, hu, hlK, hresult⟩ := hK₀ (K₀+1) (by linarith)
  exact gaussian_mixture_realizable hl (hl.trans hlK) hu hresult

theorem compact_fiber (u : ℝ) : IsCompact (fiber u) :=
  compact_domain.inter_right (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const)

/-- U1, proved by varying the exponent on either side of the diagonal soft
root. The A09 fiber minima and compact localization replace an implicit
function theorem for a continuously selected family of soft roots. -/
theorem critical_square_realizations (hshape : GaussianShape) (hsoft : SoftIndexTheory)
    (hconstruction : a12Spec) {Ω : Set Param} (hclosed : IsClosed Ω)
    (hΩ : Ω ⊆ domain) {K : ℝ → ℝ} (hK : softDiagonalProfile K) {x : ℝ}
    (hx : x ∈ Ioo 0 (158/1000 : ℝ)) (hint : relativeInterior Ω (square x))
    (hcon : uniqueMinOn (gaussian (K x)) (constrained Ω (x^2)) (square x))
    (hrad : 0 < radial x (K x)) :
    square x ∈ restrictedRealizable Ω ∩ offDiagonalClosure Ω := by
  have hxhalf : x ∈ Ioo 0 (1/2 : ℝ) := ⟨hx.1, by linarith [hx.2]⟩
  have hl : 0 < K x := (hK.2 x ⟨hx.1, hx.2.le⟩).1
  have hbase : scaleSlope (K x) (square x) < 0 := by
    rw [scaleSlope_square]
    have hpos : 0 < 4 * K x * x * radial x (K x) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hl) hx.1) hrad
    nlinarith
  have hsqz : z (square x) = x^2 := by simp [z, square, pow_two]
  have hsqΩ : square x ∈ Ω := ((hcon (square x)).mpr rfl).1.1
  have hfiber := diagonal_fiber hshape hK ⟨hx.1, hx.2.le⟩
  have hsqF : square x ∈ fiber (x^2) := ((hfiber (square x)).mpr rfl).1
  have hboundary := nearby_minimizers_on_fiber hclosed hΩ hxhalf hint hcon hbase
  have hsides := soft_root_sides hK ⟨hx.1, hx.2.le⟩
  obtain ⟨U, hU, hpU, hUΩ⟩ := hint
  have hopen : IsOpen {q : ℝ × Param | scaleSlope q.1 q.2 < 0} :=
    isOpen_lt continuous_scaleSlope continuous_const
  obtain ⟨V, W, hV, hW, hlV, hpW, hVW⟩ :=
    isOpen_prod_iff.mp hopen (K x) (square x) hbase
  have hsquare : square x ∈ restrictedRealizable Ω := by
    have hevent : ∀ᶠ l in 𝓝 (K x), K x < l → square x ∈ restrictedRealizable Ω := by
      filter_upwards [hboundary, hsides, hV.mem_nhds hlV, Ioi_mem_nhds hl]
        with l hbnd hside hlV' hlpos hlgt
      have hpos : 0 < l := hlpos
      have hkpos := hside.2 hlgt
      have hf := positive_k_fiber hshape hpos hxhalf hkpos
      have hcon' := fiber_unique_lifts hclosed hΩ hsqΩ hsqz hf hbnd
      have hscale := hVW (show (l,square x) ∈ V ×ˢ W from ⟨hlV', hpW⟩)
      change scaleSlope l (square x) < 0 at hscale
      exact square_construction hconstruction hclosed hΩ hxhalf
        ⟨U, hU, hpU, hUΩ⟩ hpos hcon' hkpos hscale
    have hright : ∀ᶠ l in 𝓝[>] (K x), square x ∈ restrictedRealizable Ω := by
      filter_upwards [hevent.filter_mono inf_le_left, self_mem_nhdsWithin] with l hv hlt
      exact hv hlt
    obtain ⟨l, hresult⟩ := hright.exists
    exact hresult
  refine ⟨hsquare, ?_⟩
  apply mem_closure_iff.mpr
  intro O hO hpO
  let B : Set Param := (U ∩ W) ∩ ({q : Param | q.1+q.2 < 1/2} ∩ O)
  have hB : IsOpen B := (hU.inter hW).inter
    ((isOpen_lt (continuous_fst.add continuous_snd) continuous_const).inter hO)
  have hpB : square x ∈ B := ⟨⟨hpU, hpW⟩, ⟨by dsimp [square]; linarith [hx.2], hpO⟩⟩
  have hlocal : ∀ᶠ l in 𝓝 (K x), ∀ p ∈ fiber (x^2),
      energyAt l p ≤ energyAt l (square x) → p ∈ B :=
    minimizer_concentration (compact_fiber (x^2)) hfiber hB hpB
  have hevent : ∀ᶠ l in 𝓝 (K x), l < K x →
      (O ∩ (restrictedRealizable Ω ∩ offDiagonal)).Nonempty := by
    filter_upwards [hboundary, hsides, hlocal, hV.mem_nhds hlV, Ioi_mem_nhds hl]
      with l hbnd hside hloc hlV' hlpos hllt
    have hpos : 0 < l := hlpos
    obtain ⟨p, hpa, hpab, hpb, hpz, hpk, hpf, hpcurv⟩ :=
      negative_k_fiber hshape hpos hxhalf (hside.1 hllt)
    have hpmin := (hpf p).mpr rfl
    have hpB' : p ∈ B := hloc p hpmin.1 (hpmin.2 (square x) hsqF)
    have hpΩ : p ∈ Ω := hUΩ ⟨hpmin.1.1, hpB'.1.1⟩
    have hpsoft : p ∈ softIndexDomain := ⟨hpa, hpab, hpB'.2.1⟩
    have hpint : relativeInterior Ω p := ⟨U, hU, hpB'.1.1, hUΩ⟩
    have hcon' := fiber_unique_lifts hclosed hΩ hpΩ hpz hpf hbnd
    have hscale := hVW (show (l,p) ∈ V ×ˢ W from ⟨hlV', hpB'.1.2⟩)
    change scaleSlope l p < 0 at hscale
    have hreal : p ∈ restrictedRealizable Ω := by
      apply off_diagonal_construction hconstruction hsoft hclosed hΩ hpsoft hpb hpint hpos
      · simpa only [hpz] using hcon'
      · exact hpk
      · exact hscale
      · simpa only [hpz] using hpcurv
    exact ⟨p, hpB'.2.2, hreal, hpab⟩
  have hleft : ∀ᶠ l in 𝓝[<] (K x),
      (O ∩ (restrictedRealizable Ω ∩ offDiagonal)).Nonempty := by
    filter_upwards [hevent.filter_mono inf_le_left, self_mem_nhdsWithin] with l hv hlt
    exact hv hlt
  obtain ⟨l, hresult⟩ := hleft.exists
  exact hresult

end A17

/-- Every retained interior square is realizable and is approached by
retained non-diagonal realizations. -/
theorem a17 : a17Spec := by
  intro hshape hsoft hconstruction hnest s l t m A L lT s₀ l₀ K hexact hs₀ hK
    _hKendpoint hrad e he Ω hclosed hΩ hint x hx
  have hΩdomain : Ω ⊆ domain := fun p hp => (hΩ hp).1
  by_cases hxt : x < t
  · exact A17.low_depth hexact hΩdomain ⟨hx.1, hxt⟩ (hint x hx)
  · have htx : t ≤ x := le_of_not_gt hxt
    have ht : diagonalCritical t m := hexact.2.2.2.1
    have hcon := A17.constrained_square hshape hnest ht hs₀ hK hx.1 htx hx.2 he.2 hΩ (hint x hx)
    have hxupper : x < (158/1000 : ℝ) := by
      have hsbound := hs₀.1.2
      norm_num at hsbound
      linarith [hx.2, he.2]
    exact A17.critical_square_realizations hshape hsoft hconstruction hclosed hΩdomain hK
      ⟨hx.1, hxupper⟩ (hint x hx) hcon (hrad x ⟨hx.1, hx.2.trans_le he.2⟩)

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain

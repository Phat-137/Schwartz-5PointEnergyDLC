import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import FivePointMonotone.Solutions.Riesz.RZ6

/-!
# PD-N15: natural deletion area

The prescribed area bounds are proved by a finite affine-strip certificate on
128 equal horizontal intervals. This replaces the reference square/quadtree
cover by a smaller exact cover of the ordered triangle.

* Coordinate strict convexity turns certified boundary signs and derivative
  signs into whole-slice inner/outer bounds.
* The radial critical equation excludes the prefix below b = 5/32.
* Affine trapezoid areas are proved by product measure and integration, and the
  half-open b-intervals form an exact disjoint partition up to a null boundary.
* All exponential enclosures and all rational row comparisons are checked by
  the Lean kernel. Candidate generation does not enter any proof assumption.
  The row decisions are separate declarations to keep replay memory bounded.
-/


open scoped Topology ENNReal
open Set Filter MeasureTheory

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone.PhaseDiagram.Domain
noncomputable section
namespace N15Geo

def partialA (l a b : ℝ) : ℝ :=
  2*l*(-gaussian l (-a) + 2*b*gaussian l (a*b) + 2*a*gaussian l (2*a^2-1))

theorem energy_a_hasDerivAt (l a b : ℝ) :
    HasDerivAt (fun v => energyAt l (v,b)) (partialA l a b) a := by
  have hi := hasDerivAt_id a
  have hh := (((((hi.neg.const_mul l).exp.const_mul 2).add
    (hasDerivAt_const a (2*gaussian l (-b)))).add
    (((hi.mul_const b).const_mul l).exp.const_mul 4)).add
    ((((hi.pow 2).const_mul 2).sub_const 1).const_mul l).exp).add
    (hasDerivAt_const a (gaussian l (2*b^2-1)))
  convert hh using 1
  · rfl
  · dsimp [partialA, gaussian]
    ring

theorem energy_symm (l a b : ℝ) : energyAt l (a,b) = energyAt l (b,a) := by
  unfold energyAt familyEnergy Foundation.depthEnergy
  dsimp
  rw [mul_comm a b]
  ring

theorem energy_b_hasDerivAt (l a b : ℝ) :
    HasDerivAt (fun v => energyAt l (a,v)) (partialA l b a) b := by
  have heq : (fun v => energyAt l (a,v)) = (fun v => energyAt l (v,a)) :=
    funext fun v => energy_symm l a v
  rw [heq]
  exact energy_a_hasDerivAt l b a

theorem continuous_energy : Continuous (fun q : ℝ × Param => energyAt q.1 q.2) := by
  unfold energyAt familyEnergy Foundation.depthEnergy gaussian
  fun_prop

theorem continuous_gap (l s : ℝ) : Continuous (diagonalGap l s) := by
  unfold diagonalGap energyAt familyEnergy Foundation.depthEnergy gaussian
  fun_prop

theorem partialA_square (l s : ℝ) : partialA l s s = -2*l*radial s l := by
  unfold partialA radial
  rw [show s*s = s^2 by ring]
  ring

/-- Coordinate derivatives increase toward the upper-right square. The first
exponential term makes this comparison strict when the first coordinate is smaller. -/
theorem partialA_le_square {l a b s : ℝ} (hl : 0 < l)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (has : a ≤ s) (hbs : b ≤ s) :
    partialA l a b ≤ partialA l s s ∧ (a < s → partialA l a b < partialA l s s) := by
  have hs : 0 ≤ s := ha.trans has
  have hab : a*b ≤ s*s := mul_le_mul has hbs hb hs
  have haa : a^2 ≤ s^2 := by nlinarith
  have hga : gaussian l (-s) ≤ gaussian l (-a) := by
    unfold gaussian
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hgb : gaussian l (a*b) ≤ gaussian l (s*s) := by
    unfold gaussian
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hl.le)
  have hgc : gaussian l (2*a^2-1) ≤ gaussian l (2*s^2-1) := by
    unfold gaussian
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hbterm : 2*b*gaussian l (a*b) ≤ 2*s*gaussian l (s*s) :=
    mul_le_mul (by linarith) hgb (Real.exp_pos _).le (by positivity)
  have haterm : 2*a*gaussian l (2*a^2-1) ≤ 2*s*gaussian l (2*s^2-1) :=
    mul_le_mul (by linarith) hgc (Real.exp_pos _).le (by positivity)
  constructor
  · unfold partialA
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro hlt
    have hstrict : gaussian l (-s) < gaussian l (-a) := by
      unfold gaussian
      exact Real.exp_lt_exp.mpr (by nlinarith)
    unfold partialA
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)


def secondA (l a b : ℝ) : ℝ :=
  2*l*(l*gaussian l (-a) + 2*l*b^2*gaussian l (a*b) +
    (2+8*l*a^2)*gaussian l (2*a^2-1))

theorem partialA_hasDerivAt (l a b : ℝ) :
    HasDerivAt (fun v => partialA l v b) (secondA l a b) a := by
  have hi := hasDerivAt_id a
  have hh := (((hi.neg.const_mul l).exp.neg.add
    (((hi.mul_const b).const_mul l).exp.const_mul (2*b))).add
    ((hi.const_mul 2).mul ((((hi.pow 2).const_mul 2).sub_const 1).const_mul l).exp)).const_mul (2*l)
  convert hh using 1
  · rfl
  · dsimp [secondA, gaussian]
    ring

theorem secondA_pos {l : ℝ} (hl : 0 < l) (a b : ℝ) : 0 < secondA l a b := by
  unfold secondA gaussian
  positivity

theorem gap_a_hasDerivAt (l s a b : ℝ) :
    HasDerivAt (fun v => diagonalGap l s (v,b)) (partialA l a b) a := by
  exact (energy_a_hasDerivAt l a b).sub_const _

theorem gap_strictConvex {l : ℝ} (hl : 0 < l) (s b : ℝ) :
    StrictConvexOn ℝ univ (fun a => diagonalGap l s (a,b)) := by
  apply strictConvexOn_univ_of_deriv2_pos
  · unfold diagonalGap energyAt familyEnergy Foundation.depthEnergy gaussian
    fun_prop
  · intro a
    have hd : deriv (fun a => diagonalGap l s (a,b)) = fun a => partialA l a b :=
      funext fun a => (gap_a_hasDerivAt l s a b).deriv
    change 0 < deriv (deriv (fun a => diagonalGap l s (a,b))) a
    rw [hd, (partialA_hasDerivAt l a b).deriv]
    exact secondA_pos hl a b

theorem below_square_nonneg {l s a b : ℝ} (hl : 0 < l)
    (hrad : radial s l = 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (has : a ≤ s) (hbs : b ≤ s) : 0 ≤ diagonalGap l s (a,b) := by
  have hs : 0 ≤ s := ha.trans has
  have hbase : partialA l s s = 0 := by rw [partialA_square, hrad]; ring
  have hA : AntitoneOn (fun a => energyAt l (a,s)) (Icc a s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by
      unfold energyAt familyEnergy Foundation.depthEnergy gaussian; fun_prop)
    · intro v hv
      exact (energy_a_hasDerivAt l v s).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      rw [(energy_a_hasDerivAt l v s).deriv]
      exact (partialA_le_square hl (ha.trans hv.1.le) hs hv.2.le le_rfl).1.trans hbase.le
  have hB : AntitoneOn (fun b => energyAt l (a,b)) (Icc b s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by
      unfold energyAt familyEnergy Foundation.depthEnergy gaussian; fun_prop)
    · intro v hv
      exact (energy_b_hasDerivAt l a v).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      rw [(energy_b_hasDerivAt l a v).deriv]
      exact (partialA_le_square hl (hb.trans hv.1.le) ha hv.2.le has).1.trans hbase.le
  exact sub_nonneg.mpr ((hA ⟨le_rfl,has⟩ ⟨has,le_rfl⟩ has).trans
    (hB ⟨le_rfl,hbs⟩ ⟨hbs,le_rfl⟩ hbs))

theorem convex_negative_between {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {a b x : ℝ} (ha : f a < 0) (hb : f b < 0) (hx : x ∈ Icc a b) :
    f x < 0 := by
  exact ((hf.convex_lt 0).ordConnected.out ⟨mem_univ _,ha⟩ ⟨mem_univ _,hb⟩ hx).2

theorem convex_nonnegative_left {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {a x d : ℝ} (hd : HasDerivAt f d a) (ha : 0 ≤ f a) (hs : d ≤ 0)
    (hx : x ≤ a) : 0 ≤ f x := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · have h := hf.slope_le_of_hasDerivAt (mem_univ x) (mem_univ a) hlt hd
    rw [slope_def_field] at h
    have hn := (div_le_iff₀ (sub_pos.mpr hlt)).mp h
    have : d * (a-x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hx)
    linarith
  · exact ha

theorem convex_nonnegative_right {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {a x d : ℝ} (hd : HasDerivAt f d a) (ha : 0 ≤ f a) (hs : 0 ≤ d)
    (hx : a ≤ x) : 0 ≤ f x := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · have h := hf.le_slope_of_hasDerivAt (mem_univ a) (mem_univ x) hlt hd
    rw [slope_def_field] at h
    have hn := (le_div_iff₀ (sub_pos.mpr hlt)).mp h
    have : 0 ≤ d * (x-a) := mul_nonneg hs (sub_nonneg.mpr hx)
    linarith
  · exact ha

end N15Geo
end
end FivePointMonotone.Solutions.PhaseDiagram.Domain

open scoped ENNReal
open Set MeasureTheory

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Trapezoid
noncomputable section

/-- A half-open horizontal strip between two graph boundaries. -/
def strip (b0 b1 : ℝ) (L R : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Ico b0 b1 ∧ p.1 ∈ Ico (L p.2) (R p.2)}

lemma measurableSet_strip (b0 b1 : ℝ) {L R : ℝ → ℝ}
    (hL : Continuous L) (hR : Continuous R) : MeasurableSet (strip b0 b1 L R) := by
  exact (measurableSet_Ico.preimage measurable_snd).inter
    (((isClosed_le (hL.comp continuous_snd) continuous_fst).measurableSet).inter
      ((isOpen_lt continuous_fst (hR.comp continuous_snd)).measurableSet))

lemma volume_strip_eq_lintegral (b0 b1 : ℝ) {L R : ℝ → ℝ}
    (hL : Continuous L) (hR : Continuous R) :
    volume (strip b0 b1 L R) =
      ∫⁻ b in Ico b0 b1, ENNReal.ofReal (R b - L b) := by
  change (volume.prod volume) (strip b0 b1 L R) = _
  rw [Measure.prod_apply_symm (measurableSet_strip b0 b1 hL hR),
    ← lintegral_indicator measurableSet_Ico]
  apply lintegral_congr
  intro b
  by_cases hb : b ∈ Ico b0 b1
  · have hs : (fun a : ℝ => (a, b)) ⁻¹' strip b0 b1 L R = Ico (L b) (R b) := by
      ext a
      change (b ∈ Ico b0 b1 ∧ a ∈ Ico (L b) (R b)) ↔ a ∈ Ico (L b) (R b)
      simp only [hb, true_and]
    simp [hs, hb, Real.volume_Ico]
  · have hs : (fun a : ℝ => (a, b)) ⁻¹' strip b0 b1 L R = ∅ := by
      ext a
      change (b ∈ Ico b0 b1 ∧ a ∈ Ico (L b) (R b)) ↔ False
      simp only [hb, false_and]
    simp [hs, hb]

lemma volume_strip_eq_integral (b0 b1 : ℝ) {L R : ℝ → ℝ}
    (hL : Continuous L) (hR : Continuous R)
    (hwidth : ∀ b ∈ Ico b0 b1, L b ≤ R b) :
    volume (strip b0 b1 L R) = ENNReal.ofReal (∫ b in Ico b0 b1, R b - L b) := by
  rw [volume_strip_eq_lintegral b0 b1 hL hR]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · exact (hR.sub hL).integrableOn_Icc.mono_set Ico_subset_Icc_self
  · change ∀ᵐ b ∂volume.restrict (Ico b0 b1), 0 ≤ R b - L b
    rw [ae_restrict_iff' measurableSet_Ico]
    exact Filter.Eventually.of_forall fun b hb => sub_nonneg.mpr (hwidth b hb)

/-- Exact affine trapezoid area, with coefficients for its two boundaries. -/
lemma volume_strip_affine (b0 b1 lm lc rm rc : ℝ) (h01 : b0 ≤ b1)
    (hwidth : ∀ b ∈ Ico b0 b1, lm * b + lc ≤ rm * b + rc) :
    volume (strip b0 b1 (fun b => lm * b + lc) (fun b => rm * b + rc)) =
      ENNReal.ofReal ((b1 - b0) *
        (((rm * b0 + rc) - (lm * b0 + lc)) +
          ((rm * b1 + rc) - (lm * b1 + lc))) / 2) := by
  have hL : Continuous (fun b : ℝ => lm * b + lc) := by fun_prop
  have hR : Continuous (fun b : ℝ => rm * b + rc) := by fun_prop
  rw [volume_strip_eq_integral b0 b1 hL hR hwidth,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h01]
  congr 1
  have hderiv (b : ℝ) :
      HasDerivAt (fun b : ℝ => (rm-lm) * b ^ 2 / 2 + (rc-lc) * b)
        ((rm*b+rc) - (lm*b+lc)) b := by
    convert (((hasDerivAt_id b).pow 2).const_mul (rm-lm) |>.div_const 2).add
      ((hasDerivAt_id b).const_mul (rc-lc)) using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hderiv b)
    ((hR.sub hL).intervalIntegrable _ _)]
  ring

lemma affine_le_of_endpoints {b0 b1 lm lc rm rc b : ℝ}
    (h0 : lm*b0+lc ≤ rm*b0+rc) (h1 : lm*b1+lc ≤ rm*b1+rc)
    (hb : b ∈ Icc b0 b1) : lm*b+lc ≤ rm*b+rc := by
  by_cases hm : lm ≤ rm
  · nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hb.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hm))
      (sub_nonneg.mpr hb.2)]

/-- The affine area formula only needs ordering of its boundaries at both ends. -/
lemma volume_strip_affine_of_endpoints (b0 b1 lm lc rm rc : ℝ) (h01 : b0 ≤ b1)
    (h0 : lm*b0+lc ≤ rm*b0+rc) (h1 : lm*b1+lc ≤ rm*b1+rc) :
    volume (strip b0 b1 (fun b => lm*b+lc) (fun b => rm*b+rc)) =
      ENNReal.ofReal ((b1-b0) *
        (((rm*b0+rc)-(lm*b0+lc)) + ((rm*b1+rc)-(lm*b1+lc))) / 2) := by
  apply volume_strip_affine _ _ _ _ _ _ h01
  intro b hb
  exact affine_le_of_endpoints h0 h1 (Ico_subset_Icc_self hb)

/-- The affine boundary joining prescribed endpoint values. -/
def affineLine (b0 b1 v0 v1 b : ℝ) : ℝ :=
  (v1-v0)/(b1-b0)*b + (v0-(v1-v0)/(b1-b0)*b0)

@[simp] lemma affineLine_left (b0 b1 v0 v1 : ℝ) :
    affineLine b0 b1 v0 v1 b0 = v0 := by
  unfold affineLine
  ring

@[simp] lemma affineLine_right {b0 b1 : ℝ} (h01 : b0 ≠ b1) (v0 v1 : ℝ) :
    affineLine b0 b1 v0 v1 b1 = v1 := by
  unfold affineLine
  field_simp [sub_ne_zero.mpr h01.symm]
  ring

/-- Endpoint-value form of the exact trapezoid area. -/
lemma volume_strip_affineLine (b0 b1 l0 l1 r0 r1 : ℝ) (h01 : b0 < b1)
    (h0 : l0 ≤ r0) (h1 : l1 ≤ r1) :
    volume (strip b0 b1 (affineLine b0 b1 l0 l1) (affineLine b0 b1 r0 r1)) =
      ENNReal.ofReal ((b1-b0) * ((r0-l0)+(r1-l1)) / 2) := by
  have hl : affineLine b0 b1 l0 l1 b1 = l1 := affineLine_right h01.ne _ _
  have hr : affineLine b0 b1 r0 r1 b1 = r1 := affineLine_right h01.ne _ _
  have hend : affineLine b0 b1 l0 l1 b1 ≤ affineLine b0 b1 r0 r1 b1 := by
    simpa only [hl, hr] using h1
  have hstart : affineLine b0 b1 l0 l1 b0 ≤ affineLine b0 b1 r0 r1 b0 := by
    simpa only [affineLine_left] using h0
  have harea := volume_strip_affine_of_endpoints b0 b1
    ((l1-l0)/(b1-b0)) (l0-(l1-l0)/(b1-b0)*b0)
    ((r1-r0)/(b1-b0)) (r0-(r1-r0)/(b1-b0)*b0) h01.le hstart hend
  change volume (strip b0 b1 (affineLine b0 b1 l0 l1) (affineLine b0 b1 r0 r1)) =
    ENNReal.ofReal ((b1-b0) *
      ((affineLine b0 b1 r0 r1 b0 - affineLine b0 b1 l0 l1 b0) +
        (affineLine b0 b1 r0 r1 b1 - affineLine b0 b1 l0 l1 b1)) / 2) at harea
  simpa only [affineLine_left, hl, hr] using harea

lemma strip_disjoint_of_interval_disjoint {b0 b1 c0 c1 : ℝ} {L R M N : ℝ → ℝ}
    (h : Disjoint (Ico b0 b1) (Ico c0 c1)) :
    Disjoint (strip b0 b1 L R) (strip c0 c1 M N) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact Set.disjoint_left.mp h hp.1 hq.1

/-- Summation over disjoint b-intervals does not require any horizontal separation. -/
lemma volume_biUnion_strip {ι : Type*} (s : Finset ι) (b0 b1 : ι → ℝ)
    (L R : ι → ℝ → ℝ)
    (hL : ∀ i ∈ s, Continuous (L i)) (hR : ∀ i ∈ s, Continuous (R i))
    (hdis : PairwiseDisjoint (↑s : Set ι) (fun i => Ico (b0 i) (b1 i))) :
    volume (⋃ i ∈ s, strip (b0 i) (b1 i) (L i) (R i)) =
      ∑ i ∈ s, volume (strip (b0 i) (b1 i) (L i) (R i)) := by
  apply measure_biUnion_finset
  · intro i hi j hj hij
    exact strip_disjoint_of_interval_disjoint (hdis hi hj hij)
  · intro i hi
    exact measurableSet_strip _ _ (hL i hi) (hR i hi)

/-- A directly summable certificate form: the union volume is `ofReal` of the
sum of its rational trapezoid-area expressions. -/
lemma volume_biUnion_affineLine {ι : Type*} (s : Finset ι)
    (b0 b1 l0 l1 r0 r1 : ι → ℝ)
    (h01 : ∀ i ∈ s, b0 i < b1 i)
    (h0 : ∀ i ∈ s, l0 i ≤ r0 i) (h1 : ∀ i ∈ s, l1 i ≤ r1 i)
    (hdis : PairwiseDisjoint (↑s : Set ι) (fun i => Ico (b0 i) (b1 i))) :
    volume (⋃ i ∈ s, strip (b0 i) (b1 i)
      (affineLine (b0 i) (b1 i) (l0 i) (l1 i))
      (affineLine (b0 i) (b1 i) (r0 i) (r1 i))) =
    ENNReal.ofReal (∑ i ∈ s,
      (b1 i-b0 i) * ((r0 i-l0 i)+(r1 i-l1 i)) / 2) := by
  rw [volume_biUnion_strip s b0 b1 _ _
    (fun i _ => by unfold affineLine; fun_prop)
    (fun i _ => by unfold affineLine; fun_prop) hdis]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i hi
    exact volume_strip_affineLine _ _ _ _ _ _ (h01 i hi) (h0 i hi) (h1 i hi)
  · intro i hi
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (h01 i hi).le)
      (add_nonneg (sub_nonneg.mpr (h0 i hi)) (sub_nonneg.mpr (h1 i hi)))) (by norm_num)

/-- Any full horizontal line has planar Lebesgue measure zero. -/
lemma volume_horizontal_line (u : ℝ) : volume {p : ℝ × ℝ | p.2 = u} = 0 := by
  have hs : {p : ℝ × ℝ | p.2 = u} = univ ×ˢ ({u} : Set ℝ) := by
    ext p
    simp
  rw [hs]
  change (volume.prod volume) (univ ×ˢ ({u} : Set ℝ)) = 0
  rw [Measure.prod_prod]
  simp

/-- Cutting off a closed upper b-boundary changes no planar volume, without
requiring that `S` itself is measurable. -/
lemma volume_cut_below (S : Set (ℝ × ℝ)) (u : ℝ)
    (hS : S ⊆ {p | p.2 ≤ u}) :
    volume (S ∩ {p | p.2 < u}) = volume S := by
  have hs : S ∩ {p | p.2 < u} = S \ {p | p.2 = u} := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.1, ne_of_lt hp.2⟩
    · intro hp
      exact ⟨hp.1, lt_of_le_of_ne (hS hp.1) hp.2⟩
  rw [hs]
  exact measure_sdiff_null (volume_horizontal_line u)

open FivePointMonotone.PhaseDiagram.Domain in
lemma volume_stableDeletion_cut_below (s l : ℝ) :
    volume (stableDeletion s l ∩ {p | p.2 < 1/2}) = volume (stableDeletion s l) := by
  apply volume_cut_below
  intro p hp
  exact hp.1.2.2

/-- Adjacent half-open intervals give an exact finite partition, including
repeated grid values (whose intervals are empty). -/
lemma biUnion_grid_Ico (g : ℕ → ℝ) (hg : Monotone g) (n : ℕ) :
    (⋃ i ∈ Finset.range n, Ico (g i) (g (i+1))) = Ico (g 0) (g n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, ih, union_comm]
    exact Ico_union_Ico_eq_Ico (hg (Nat.zero_le n)) (hg (Nat.le_succ n))

lemma pairwise_grid_Ico (g : ℕ → ℝ) (hg : Monotone g) :
    Pairwise (fun i j : ℕ => Disjoint (Ico (g i) (g (i+1)))
      (Ico (g j) (g (j+1)))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact (not_lt_of_ge hy.1) (hx.2.trans_le (hg (Nat.succ_le_of_lt hij)))
  · exact (not_lt_of_ge hx.1) (hy.2.trans_le (hg (Nat.succ_le_of_lt hji)))

lemma pairwiseDisjoint_grid_Ico (g : ℕ → ℝ) (hg : Monotone g) (n : ℕ) :
    PairwiseDisjoint (↑(Finset.range n) : Set ℕ)
      (fun i => Ico (g i) (g (i+1))) :=
  (pairwise_grid_Ico g hg).set_pairwise _

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Trapezoid

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Bridge
open Set MeasureTheory
open FivePointMonotone.PhaseDiagram.Domain
open N15Trapezoid N15Geo
noncomputable section

/-- The common parameter of an affine strip; endpoints correspond to -1 and 1. -/
def coord (b0 b1 b : ℝ) : ℝ := (2*b-b0-b1)/(b1-b0)

lemma coord_abs_le {b0 b1 b : ℝ} (h01 : b0 < b1) (hb : b ∈ Icc b0 b1) :
    |coord b0 b1 b| ≤ 1 := by
  rw [abs_le]
  unfold coord
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr h01)).mpr
    nlinarith [hb.1]
  · apply (div_le_iff₀ (sub_pos.mpr h01)).mpr
    nlinarith [hb.2]

lemma coord_identity {b0 b1 : ℝ} (h01 : b0 < b1) (b : ℝ) :
    (b0+b1)/2 + (b1-b0)/2*coord b0 b1 b = b := by
  unfold coord
  field_simp [sub_ne_zero.mpr h01.ne']
  ring

lemma affineLine_coord {b0 b1 : ℝ} (h01 : b0 < b1) (v0 v1 b : ℝ) :
    affineLine b0 b1 v0 v1 b = (v0+v1)/2 + (v1-v0)/2*coord b0 b1 b := by
  unfold affineLine coord
  field_simp [sub_ne_zero.mpr h01.ne']
  ring

lemma affineLine_mono_endpoints {b0 b1 u0 u1 v0 v1 b : ℝ} (h01 : b0 < b1)
    (h0 : u0 ≤ v0) (h1 : u1 ≤ v1) (hb : b ∈ Icc b0 b1) :
    affineLine b0 b1 u0 u1 b ≤ affineLine b0 b1 v0 v1 b := by
  apply affine_le_of_endpoints (b0 := b0) (b1 := b1) (b := b) (hb := hb)
  · change affineLine b0 b1 u0 u1 b0 ≤ affineLine b0 b1 v0 v1 b0
    simpa only [affineLine_left] using h0
  · change affineLine b0 b1 u0 u1 b1 ≤ affineLine b0 b1 v0 v1 b1
    simpa only [affineLine_right h01.ne] using h1

lemma affineLine_zero (b0 b1 b : ℝ) : affineLine b0 b1 0 0 b = 0 := by
  simp [affineLine]

lemma affineLine_identity {b0 b1 : ℝ} (h01 : b0 < b1) (b : ℝ) :
    affineLine b0 b1 b0 b1 b = b := by
  simp [affineLine, sub_ne_zero.mpr h01.ne']

/-- A row's endpoint data are exact rationals, not floating-point inputs. -/
structure Row where
  ol0 : ℚ
  ol1 : ℚ
  or0 : ℚ
  or1 : ℚ
  il0 : ℚ
  il1 : ℚ
  ir0 : ℚ
  ir1 : ℚ
  hasInner : Bool
  deriving Repr

def line (b0 b1 v0 v1 : ℚ) : ℝ → ℝ := affineLine b0 b1 v0 v1

def outer (b0 b1 : ℚ) (r : Row) : Set Param :=
  strip b0 b1 (line b0 b1 r.ol0 r.ol1) (line b0 b1 r.or0 r.or1)

def inner (b0 b1 : ℚ) (r : Row) : Set Param :=
  if r.hasInner then strip b0 b1 (line b0 b1 r.il0 r.il1) (line b0 b1 r.ir0 r.ir1)
  else ∅

def outerWeight (b0 b1 : ℚ) (r : Row) : ℚ :=
  (b1-b0)*((r.or0-r.ol0)+(r.or1-r.ol1))/2

def innerWeight (b0 b1 : ℚ) (r : Row) : ℚ :=
  if r.hasInner then (b1-b0)*((r.ir0-r.il0)+(r.ir1-r.il1))/2 else 0

structure RowBounds (b0 b1 : ℚ) (r : Row) : Prop where
  b_lt : b0 < b1
  b_nonneg : 0 ≤ b0
  b_half : b1 ≤ 1/2
  outer0 : r.ol0 ≤ r.or0
  outer1 : r.ol1 ≤ r.or1
  inner0 : r.hasInner = true → 0 ≤ r.il0 ∧ r.il0 ≤ r.ir0 ∧ r.ir0 ≤ b0
  inner1 : r.hasInner = true → 0 ≤ r.il1 ∧ r.il1 ≤ r.ir1 ∧ r.ir1 ≤ b1

structure RowFences (s l : ℝ) (b0 b1 : ℚ) (r : Row) : Prop where
  left : ∀ b ∈ Icc (b0 : ℝ) (b1 : ℝ),
    line b0 b1 r.ol0 r.ol1 b = 0 ∨
    (0 ≤ diagonalGap l s (line b0 b1 r.ol0 r.ol1 b,b) ∧
      partialA l (line b0 b1 r.ol0 r.ol1 b) b ≤ 0)
  right : ∀ b ∈ Icc (b0 : ℝ) (b1 : ℝ),
    0 ≤ diagonalGap l s (line b0 b1 r.or0 r.or1 b,b) ∧
      0 ≤ partialA l (line b0 b1 r.or0 r.or1 b) b
  inside : r.hasInner = true → ∀ b ∈ Icc (b0 : ℝ) (b1 : ℝ),
    diagonalGap l s (line b0 b1 r.il0 r.il1 b,b) < 0 ∧
      diagonalGap l s (line b0 b1 r.ir0 r.ir1 b,b) < 0

lemma inner_subset {s l : ℝ} (hl : 0 < l) {b0 b1 : ℚ} {r : Row}
    (hbound : RowBounds b0 b1 r) (hfence : RowFences s l b0 b1 r) :
    inner b0 b1 r ⊆ stableDeletion s l := by
  intro p hp
  by_cases hi : r.hasInner = true
  · change p ∈ (if r.hasInner then _ else _) at hp
    rw [ite_eq_left hi] at hp
    have hb : p.2 ∈ Icc (b0 : ℝ) (b1 : ℝ) := Ico_subset_Icc_self hp.1
    have hb_lt : (b0 : ℝ) < b1 := by exact_mod_cast hbound.b_lt
    have h0 := hbound.inner0 hi
    have h1 := hbound.inner1 hi
    have hlo : 0 ≤ line b0 b1 r.il0 r.il1 p.2 := by
      have := affineLine_mono_endpoints hb_lt
        (show (0 : ℝ) ≤ r.il0 by exact_mod_cast h0.1)
        (show (0 : ℝ) ≤ r.il1 by exact_mod_cast h1.1) hb
      simpa only [line, affineLine_zero] using this
    have hhi : line b0 b1 r.ir0 r.ir1 p.2 ≤ p.2 := by
      have := affineLine_mono_endpoints hb_lt
        (show (r.ir0 : ℝ) ≤ b0 by exact_mod_cast h0.2.2)
        (show (r.ir1 : ℝ) ≤ b1 by exact_mod_cast h1.2.2) hb
      simpa only [line, affineLine_identity hb_lt] using this
    refine ⟨⟨hlo.trans hp.2.1, hp.2.2.le.trans hhi,
      hb.2.trans (by
        have hh : (b1 : ℝ) ≤ ((1/2 : ℚ) : ℝ) := Rat.cast_le.mpr hbound.b_half
        norm_num at hh ⊢
        exact hh)⟩, ?_⟩
    exact convex_negative_between (gap_strictConvex hl s p.2).convexOn
      (hfence.inside hi p.2 hb).1 (hfence.inside hi p.2 hb).2
      ⟨hp.2.1,hp.2.2.le⟩
  · simp only [inner, hi, Bool.false_eq_true, ite_false, mem_empty_iff_false] at hp

lemma deletion_slice_subset_outer {s l : ℝ} (hl : 0 < l) {b0 b1 : ℚ} {r : Row}
    (hfence : RowFences s l b0 b1 r) {p : Param}
    (hp : p ∈ stableDeletion s l) (hb : p.2 ∈ Ico (b0 : ℝ) (b1 : ℝ)) :
    p ∈ outer b0 b1 r := by
  have hbc : p.2 ∈ Icc (b0 : ℝ) (b1 : ℝ) := Ico_subset_Icc_self hb
  refine ⟨hb, ?_, ?_⟩
  · rcases hfence.left p.2 hbc with hz | hleft
    · rw [hz]
      exact hp.1.1
    · by_contra hn
      have h := convex_nonnegative_left (gap_strictConvex hl s p.2).convexOn
        (gap_a_hasDerivAt l s (line b0 b1 r.ol0 r.ol1 p.2) p.2)
        hleft.1 hleft.2 (le_of_not_ge hn)
      exact not_lt_of_ge h hp.2
  · by_contra hn
    have hright := hfence.right p.2 hbc
    have h := convex_nonnegative_right (gap_strictConvex hl s p.2).convexOn
      (gap_a_hasDerivAt l s (line b0 b1 r.or0 r.or1 p.2) p.2)
      hright.1 hright.2 (le_of_not_gt hn)
    exact not_lt_of_ge h hp.2

lemma volume_outer {b0 b1 : ℚ} {r : Row} (h : RowBounds b0 b1 r) :
    volume (outer b0 b1 r) = ENNReal.ofReal (outerWeight b0 b1 r : ℝ) := by
  simpa only [outer, line, outerWeight, Rat.cast_div, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_add, Rat.cast_ofNat] using
    volume_strip_affineLine (b0 : ℝ) b1 r.ol0 r.ol1 r.or0 r.or1
      (by exact_mod_cast h.b_lt) (by exact_mod_cast h.outer0)
      (by exact_mod_cast h.outer1)

lemma volume_inner {b0 b1 : ℚ} {r : Row} (h : RowBounds b0 b1 r) :
    volume (inner b0 b1 r) = ENNReal.ofReal (innerWeight b0 b1 r : ℝ) := by
  by_cases hi : r.hasInner = true
  · simp only [inner, innerWeight, hi, ite_true]
    simpa only [line, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_add,
      Rat.cast_ofNat] using
      volume_strip_affineLine (b0 : ℝ) b1 r.il0 r.il1 r.ir0 r.ir1
        (by exact_mod_cast h.b_lt) (by exact_mod_cast (h.inner0 hi).2.1)
        (by exact_mod_cast (h.inner1 hi).2.1)
  · simp [inner, innerWeight, hi]

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Bridge

open scoped BigOperators
open Set FivePointMonotone
open FivePointMonotone.PhaseDiagram.Domain
open FivePointMonotone.Solutions.Riesz.Certify
namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Interval
noncomputable section
variable {t : ℝ}

def literal (q : ℚ) : J :=
  if q.den = 1 then J.lit q.num else ⟨[q.num * S / q.den], 1, true⟩

theorem literal_sound (q : ℚ) : Encl t (literal q) (q : ℝ) := by
  unfold literal
  split_ifs with h
  · have hq : (q : ℝ) = (q.num : ℝ) := by rw [Rat.cast_def, h]; simp
    rw [hq]
    exact Encl.lit t q.num
  · intro _
    have hd : (0 : ℤ) < q.den := by exact_mod_cast q.pos
    have hdr : (0 : ℝ) < q.den := by exact_mod_cast q.pos
    let v : ℤ := q.num * S / q.den
    have hlo : (q.den : ℝ) * (v : ℝ) ≤ ((q.num * S : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_self_le (x := q.num * S) hd.ne')
    have hhi := roundUp (x := q.num * S) hd
    change ((q.num * S : ℤ) : ℝ) ≤ ((v : ℝ) + 1) * q.den at hhi
    have he : (S : ℝ) * (q : ℝ) = ((q.num * S : ℤ) : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def]
      push_cast
      ring
    simp only [value, mul_zero, add_zero, Int.cast_one]
    change |(S : ℝ) * (q : ℝ) - (v : ℝ)| ≤ 1
    rw [he, abs_le]
    have hl : (v : ℝ) ≤ ((q.num * S : ℤ) : ℝ) / (q.den : ℝ) :=
      (le_div_iff₀ hdr).mpr (by nlinarith only [hlo])
    have hu := (div_le_iff₀ hdr).mpr hhi
    constructor <;> linarith

def box (lo hi : ℚ) : J :=
  (literal ((lo + hi) / 2)).grow (Int.ceil ((S : ℚ) * ((hi - lo) / 2))) true

theorem box_sound (lo hi : ℚ) (x : ℝ) (hx : x ∈ Icc (lo : ℝ) (hi : ℝ)) :
    Encl t (box lo hi) x := by
  apply (literal_sound ((lo + hi) / 2)).grow
  intro _ _
  have hmid : |x - (((lo + hi) / 2 : ℚ) : ℝ)| ≤ (((hi - lo) / 2 : ℚ) : ℝ) := by
    push_cast
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hceil : (S : ℝ) * ((((hi - lo) / 2 : ℚ)) : ℝ) ≤
      (Int.ceil ((S : ℚ) * ((hi - lo) / 2)) : ℝ) := by
    exact_mod_cast (Int.le_ceil ((S : ℚ) * ((hi - lo) / 2)))
  rw [abs_mul, abs_of_pos spos]
  exact (mul_le_mul_of_nonneg_left hmid spos.le).trans hceil


def affine (lo hi : ℚ) : J :=
  let m := (lo+hi)/2
  let d := (hi-lo)/2
  ⟨[m.num*S/m.den, d.num*S/d.den], 2, true⟩

theorem floor_error (q : ℚ) :
    |(S : ℝ)*(q : ℝ) - ((q.num*S/q.den : ℤ) : ℝ)| ≤ 1 := by
  by_cases h : q.den = 1
  · simp only [h, Int.ediv_one, Int.cast_mul, Rat.cast_def,
      Nat.cast_one, div_one]
    rw [mul_comm, sub_self, abs_zero]
    norm_num
  · have hs := (literal_sound (t := 0) q) (by simp [literal, h])
    simpa only [literal, ite_eq_right h, value, mul_zero, add_zero, Int.cast_one] using hs

theorem affine_sound (lo hi : ℚ) (ht : |t| ≤ 1) :
    Encl t (affine lo hi) ((((lo+hi)/2 : ℚ) : ℝ) + (((hi-lo)/2 : ℚ) : ℝ)*t) := by
  let m := (lo+hi)/2
  let d := (hi-lo)/2
  intro _
  change |(S : ℝ)*((m : ℝ)+(d : ℝ)*t) -
    (↑(m.num*S/m.den) + t*(↑(d.num*S/d.den) + t*0))| ≤ (2 : ℝ)
  rw [show (S : ℝ)*((m : ℝ)+(d : ℝ)*t) -
    (↑(m.num*S/m.den) + t*(↑(d.num*S/d.den) + t*0)) =
    ((S : ℝ)*(m : ℝ)-↑(m.num*S/m.den)) +
      t*((S : ℝ)*(d : ℝ)-↑(d.num*S/d.den)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hh := (mul_le_of_le_one_left (abs_nonneg _) ht).trans (floor_error d)
  linarith only [floor_error m, hh]

theorem affine_sound_real (lo hi : ℚ) (ht : |t| ≤ 1) :
    Encl t (affine lo hi) (((lo : ℝ)+hi)/2 + ((hi : ℝ)-lo)/2*t) := by
  simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat] using affine_sound lo hi ht


def horner (a : J) (c : ℕ → J) : ℕ → J
  | 0 => 0
  | n+1 => c 0 + a * horner a (fun i => c (i+1)) n

theorem horner_sound {a : J} {x : ℝ} (ha : Encl t a x) (ht : |t| ≤ 1)
    (c : ℕ → J) (g : ℕ → ℝ) (n : ℕ) (hc : ∀ i, Encl t (c i) (g i)) :
    Encl t (horner a c n) (∑ i ∈ Finset.range n, x^i * g i) := by
  induction n generalizing c g with
  | zero => simpa [horner] using Encl.zero t
  | succ n ih =>
    have hh := (hc 0).add (ha.mul (ih (fun i => c (i+1)) (fun i => g (i+1))
      (fun i => hc (i+1))) ht)
    convert hh using 1
    · rfl
    · rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Finset.mul_sum]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring

def expSmall (a : J) : J :=
  (horner a (fun i => literal ((1 : ℚ) / i.factorial)) 23).grow 1
    (a.ok && decide (a.upper ≤ S))

theorem expSmall_sound {a : J} {x : ℝ} (ha : Encl t a x) (ht : |t| ≤ 1) :
    Encl t (expSmall a) (Real.exp x) := by
  have h := horner_sound ha ht (fun i => literal ((1 : ℚ) / i.factorial))
    (fun i => (1 : ℝ) / i.factorial) 23 (fun i => by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
        (literal_sound (t := t) ((1 : ℚ) / i.factorial)))
  simp only [mul_one_div] at h
  unfold expSmall
  apply h.grow
  intro _ hh
  obtain ⟨ho,hu⟩ := Bool.and_eq_true_iff.mp hh
  have hb : (a.upper : ℝ) ≤ S := by exact_mod_cast of_decide_eq_true hu
  have hx : |x| ≤ 1 := by
    have hv := (ha.abs_le ht ho).trans hb
    rw [abs_mul, abs_of_pos spos] at hv
    exact le_of_mul_le_mul_left (by simpa using hv) spos
  rw [abs_mul, abs_of_pos spos]
  apply (mul_le_mul_of_nonneg_left (Real.exp_bound hx (by decide : 0 < 23)) spos.le).trans
  have hp : |x|^23 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  norm_num [S, Nat.factorial]
  linarith only [hp]

def expFull (a : J) : J :=
  let e := expSmall (a * literal (1/8))
  let e2 := e*e
  let e4 := e2*e2
  e4*e4

theorem expFull_sound {a : J} {x : ℝ} (ha : Encl t a x) (ht : |t| ≤ 1) :
    Encl t (expFull a) (Real.exp x) := by
  have h0 : Encl t (a * literal (1/8)) (x/8) := by
    convert ha.mul (literal_sound (1/8)) ht using 1
    norm_num
    ring
  have h1 := expSmall_sound h0 ht
  have h2 := h1.mul h1 ht
  have h4 := h2.mul h2 ht
  have h8 := h4.mul h4 ht
  convert h8 using 1
  · rfl
  · simp only [← Real.exp_add]
    congr 1
    ring

def gaussJ (l x : J) : J := expFull (l*x)
theorem gaussJ_sound {lj xj : J} {l x : ℝ}
    (hl : Encl t lj l) (hx : Encl t xj x) (ht : |t| ≤ 1) :
    Encl t (gaussJ lj xj) (gaussian l x) := expFull_sound (hl.mul hx ht) ht

def energyJ (l a b : J) : J :=
  2*gaussJ l (-a) + 2*gaussJ l (-b) + 4*gaussJ l (a*b) +
    gaussJ l (2*(a*a)-1) + gaussJ l (2*(b*b)-1)

theorem energyJ_sound {lj aj bj : J} {l a b : ℝ}
    (hl : Encl t lj l) (ha : Encl t aj a) (hb : Encl t bj b) (ht : |t| ≤ 1) :
    Encl t (energyJ lj aj bj) (energyAt l (a,b)) := by
  have hfour : Encl t (4 : J) (4 : ℝ) := Encl.num t 4
  have h := (((((Encl.two t).mul (gaussJ_sound hl ha.neg ht) ht).add
    ((Encl.two t).mul (gaussJ_sound hl hb.neg ht) ht)).add
    (hfour.mul (gaussJ_sound hl (ha.mul hb ht) ht) ht)).add
    (gaussJ_sound hl (((Encl.two t).mul (ha.mul ha ht) ht).sub (Encl.one t)) ht)).add
    (gaussJ_sound hl (((Encl.two t).mul (hb.mul hb ht) ht).sub (Encl.one t)) ht)
  simpa only [energyJ, energyAt, familyEnergy, Foundation.depthEnergy, pow_two] using h

def gapJ (s l a b : J) : J := energyJ l a b - energyJ l s s

theorem gapJ_sound {sj lj aj bj : J} {s l a b : ℝ}
    (hs : Encl t sj s) (hl : Encl t lj l) (ha : Encl t aj a) (hb : Encl t bj b)
    (ht : |t| ≤ 1) : Encl t (gapJ sj lj aj bj) (diagonalGap l s (a,b)) :=
  (energyJ_sound hl ha hb ht).sub (energyJ_sound hl hs hs ht)

def partialA (l a b : ℝ) : ℝ :=
  2*l*(-gaussian l (-a) + 2*b*gaussian l (a*b) + 2*a*gaussian l (2*a^2-1))
def partialAJ (l a b : J) : J :=
  2*l*(-gaussJ l (-a) + 2*b*gaussJ l (a*b) + 2*a*gaussJ l (2*(a*a)-1))

theorem partialAJ_sound {lj aj bj : J} {l a b : ℝ}
    (hl : Encl t lj l) (ha : Encl t aj a) (hb : Encl t bj b) (ht : |t| ≤ 1) :
    Encl t (partialAJ lj aj bj) (partialA l a b) := by
  have h := ((Encl.two t).mul hl ht).mul
    (((gaussJ_sound hl ha.neg ht).neg.add
      (((Encl.two t).mul hb ht).mul (gaussJ_sound hl (ha.mul hb ht) ht) ht)).add
      (((Encl.two t).mul ha ht).mul
        (gaussJ_sound hl (((Encl.two t).mul (ha.mul ha ht) ht).sub (Encl.one t)) ht) ht)) ht
  simpa only [partialAJ, partialA, pow_two] using h

def inside (g : J) : Bool := (-g).pos
theorem inside_sound {g : J} {v : ℝ} (he : Encl t g v) (ht : |t| ≤ 1)
    (h : inside g = true) : v < 0 := neg_pos.mp (he.neg.positive ht h)

def outside (g : J) : Bool := g.ok && decide (0 ≤ g.lower)
theorem outside_sound {g : J} {v : ℝ} (he : Encl t g v) (ht : |t| ≤ 1)
    (h : outside g = true) : 0 ≤ v := by
  obtain ⟨ho,hg⟩ := Bool.and_eq_true_iff.mp h
  have h0 : (0 : ℝ) ≤ g.lower := by exact_mod_cast of_decide_eq_true hg
  exact nonneg_of_mul_nonneg_right (h0.trans (he.lower ht ho)) spos

def sBox : J := box (15777882923426/10^14) (15777882923428/10^14)
def lBox : J := box (6302371340488/10^12) (6302371340492/10^12)

theorem sBox_sound {s l : ℝ} (hs : stableCritical s l) : Encl t sBox s :=
  box_sound _ _ _ (by simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] using hs.1)
theorem lBox_sound {s l : ℝ} (hs : stableCritical s l) : Encl t lBox l :=
  box_sound _ _ _ (by simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] using hs.2.1)


def eqJ (a b : J) : Bool := decide (a.c=b.c ∧ a.r=b.r ∧ a.ok=b.ok)
theorem eqJ_sound {a b : J} (he : eqJ a b = true) : a=b := by
  have hh : a.c=b.c ∧ a.r=b.r ∧ a.ok=b.ok := of_decide_eq_true he
  cases a
  cases b
  simp_all

def squareCache : J := ⟨[29110094966350621489598], 4649643348, true⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem squareCache_eq : energyJ lBox sBox sBox = squareCache := by
  exact eqJ_sound (by decide +kernel)

theorem squareCache_sound {s l : ℝ} (hs : stableCritical s l) (ht : |t| ≤ 1) :
    Encl t squareCache (energyAt l (s,s)) := by
  rw [← squareCache_eq]
  exact energyJ_sound (lBox_sound hs) (sBox_sound hs) (sBox_sound hs) ht

def stableGapJ (a b : J) : J := energyJ lBox a b-squareCache

theorem stableGapJ_sound {a b s l : ℝ} {aj bj : J} (hs : stableCritical s l)
    (ha : Encl t aj a) (hb : Encl t bj b) (ht : |t| ≤ 1) :
    Encl t (stableGapJ aj bj) (diagonalGap l s (a,b)) :=
  (energyJ_sound (lBox_sound hs) ha hb ht).sub (squareCache_sound hs ht)

theorem energy_a_hasDerivAt (l a b : ℝ) :
    HasDerivAt (fun v => energyAt l (v,b)) (partialA l a b) a := by
  have hi := hasDerivAt_id a
  have hh := (((((hi.neg.const_mul l).exp.const_mul 2).add
    (hasDerivAt_const a (2*gaussian l (-b)))).add
    (((hi.mul_const b).const_mul l).exp.const_mul 4)).add
    ((((hi.pow 2).const_mul 2).sub_const 1).const_mul l).exp).add
    (hasDerivAt_const a (gaussian l (2*b^2-1)))
  convert hh using 1
  · rfl
  · dsimp [partialA, gaussian]
    ring

theorem energy_symm (l a b : ℝ) : energyAt l (a,b) = energyAt l (b,a) := by
  unfold energyAt familyEnergy Foundation.depthEnergy
  dsimp
  rw [mul_comm a b]
  ring

theorem energy_b_hasDerivAt (l a b : ℝ) :
    HasDerivAt (fun v => energyAt l (a,v)) (partialA l b a) b := by
  have heq : (fun v => energyAt l (a,v)) = (fun v => energyAt l (v,a)) :=
    funext fun v => energy_symm l a v
  rw [heq]
  exact energy_a_hasDerivAt l b a


end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Interval

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Bridge
open Set
open FivePointMonotone.PhaseDiagram.Domain
open FivePointMonotone.Solutions.Riesz.Certify
noncomputable section

/-- All geometric endpoint inequalities are checked as exact rational comparisons. -/
def checkBounds (b0 b1 : ℚ) (r : Row) : Bool := decide (
  b0 < b1 ∧ 0 ≤ b0 ∧ b1 ≤ 1/2 ∧ r.ol0 ≤ r.or0 ∧ r.ol1 ≤ r.or1 ∧
  (r.hasInner = true → 0 ≤ r.il0 ∧ r.il0 ≤ r.ir0 ∧ r.ir0 ≤ b0) ∧
  (r.hasInner = true → 0 ≤ r.il1 ∧ r.il1 ≤ r.ir1 ∧ r.ir1 ≤ b1))

def checkLeft (b0 b1 : ℚ) (r : Row) : Bool :=
  if r.ol0 = 0 ∧ r.ol1 = 0 then true else
    (N15Interval.stableGapJ (N15Interval.affine r.ol0 r.ol1)
      (N15Interval.affine b0 b1)).pos &&
    (-(N15Interval.partialAJ N15Interval.lBox (N15Interval.affine r.ol0 r.ol1)
      (N15Interval.affine b0 b1))).pos

def checkRight (b0 b1 : ℚ) (r : Row) : Bool :=
  (N15Interval.stableGapJ (N15Interval.affine r.or0 r.or1)
    (N15Interval.affine b0 b1)).pos &&
  (N15Interval.partialAJ N15Interval.lBox (N15Interval.affine r.or0 r.or1)
    (N15Interval.affine b0 b1)).pos

def checkInside (b0 b1 : ℚ) (r : Row) : Bool :=
  if r.hasInner then
    N15Interval.inside (N15Interval.stableGapJ (N15Interval.affine r.il0 r.il1)
      (N15Interval.affine b0 b1)) &&
    N15Interval.inside (N15Interval.stableGapJ (N15Interval.affine r.ir0 r.ir1)
      (N15Interval.affine b0 b1))
  else true

/-- A small finite checker. Its tests certify whole affine segments, not sample points. -/
def checkRow (b0 b1 : ℚ) (r : Row) : Bool :=
  checkBounds b0 b1 r && checkLeft b0 b1 r && checkRight b0 b1 r && checkInside b0 b1 r

lemma checkBounds_sound {b0 b1 : ℚ} {r : Row} (h : checkBounds b0 b1 r = true) :
    RowBounds b0 b1 r := by
  rcases (of_decide_eq_true h) with ⟨h01,h0,hhalf,ho0,ho1,hi0,hi1⟩
  exact ⟨h01,h0,hhalf,ho0,ho1,hi0,hi1⟩

lemma b_encl {b0 b1 : ℚ} {b : ℝ} (h01 : b0 < b1)
    (hb : b ∈ Icc (b0 : ℝ) (b1 : ℝ)) :
    Encl (coord b0 b1 b) (N15Interval.affine b0 b1) b := by
  have hreal : (b0 : ℝ) < b1 := by exact_mod_cast h01
  have h := N15Interval.affine_sound_real b0 b1 (coord_abs_le hreal hb)
  simpa only [coord_identity hreal] using h

lemma line_encl {b0 b1 : ℚ} (v0 v1 : ℚ) {b : ℝ} (h01 : b0 < b1)
    (hb : b ∈ Icc (b0 : ℝ) (b1 : ℝ)) :
    Encl (coord b0 b1 b) (N15Interval.affine v0 v1) (line b0 b1 v0 v1 b) := by
  have hreal : (b0 : ℝ) < b1 := by exact_mod_cast h01
  rw [line, affineLine_coord hreal]
  exact N15Interval.affine_sound_real v0 v1 (coord_abs_le hreal hb)

lemma checkRow_sound {b0 b1 : ℚ} {r : Row} (h : checkRow b0 b1 r = true) :
    RowBounds b0 b1 r ∧ ∀ s l, stableCritical s l → RowFences s l b0 b1 r := by
  simp only [checkRow, Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨hbounds,hleft⟩,hright⟩,hinside⟩ := h
  have hbound := checkBounds_sound hbounds
  refine ⟨hbound, ?_⟩
  intro s l hs
  have hreal : (b0 : ℝ) < b1 := by exact_mod_cast hbound.b_lt
  constructor
  · intro b hb
    by_cases hzero : r.ol0 = 0 ∧ r.ol1 = 0
    · left
      simp only [line, hzero.1, hzero.2, Rat.cast_zero, affineLine_zero]
    · right
      have hl : (N15Interval.stableGapJ (N15Interval.affine r.ol0 r.ol1)
            (N15Interval.affine b0 b1)).pos = true ∧
          (-(N15Interval.partialAJ N15Interval.lBox (N15Interval.affine r.ol0 r.ol1)
            (N15Interval.affine b0 b1))).pos = true := by
        simpa only [checkLeft, ite_eq_right hzero, Bool.and_eq_true_iff] using hleft
      have ht := coord_abs_le hreal hb
      have ha := line_encl r.ol0 r.ol1 hbound.b_lt hb
      have hb' := b_encl hbound.b_lt hb
      have hg := N15Interval.stableGapJ_sound hs ha hb' ht
      have hd := N15Interval.partialAJ_sound (N15Interval.lBox_sound hs) ha hb' ht
      exact ⟨(hg.positive ht hl.1).le, (neg_pos.mp (hd.neg.positive ht hl.2)).le⟩
  · intro b hb
    have hr := Bool.and_eq_true_iff.mp hright
    have ht := coord_abs_le hreal hb
    have ha := line_encl r.or0 r.or1 hbound.b_lt hb
    have hb' := b_encl hbound.b_lt hb
    have hg := N15Interval.stableGapJ_sound hs ha hb' ht
    have hd := N15Interval.partialAJ_sound (N15Interval.lBox_sound hs) ha hb' ht
    exact ⟨(hg.positive ht hr.1).le, (hd.positive ht hr.2).le⟩
  · intro hi b hb
    have hin : N15Interval.inside (N15Interval.stableGapJ (N15Interval.affine r.il0 r.il1)
          (N15Interval.affine b0 b1)) = true ∧
        N15Interval.inside (N15Interval.stableGapJ (N15Interval.affine r.ir0 r.ir1)
          (N15Interval.affine b0 b1)) = true := by
      simpa only [checkInside, hi, ite_true, Bool.and_eq_true_iff] using hinside
    have ht := coord_abs_le hreal hb
    have hb' := b_encl hbound.b_lt hb
    exact ⟨N15Interval.inside_sound
      (N15Interval.stableGapJ_sound hs (line_encl r.il0 r.il1 hbound.b_lt hb) hb' ht) ht hin.1,
      N15Interval.inside_sound
      (N15Interval.stableGapJ_sound hs (line_encl r.ir0 r.ir1 hbound.b_lt hb) hb' ht) ht hin.2⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Bridge

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Aggregate
open Set MeasureTheory
open FivePointMonotone.PhaseDiagram.Domain
open N15Geo N15Trapezoid N15Bridge
noncomputable section

/-- The uniform rational b-grid used by the finite area certificate. -/
def grid (i : ℕ) : ℚ := (640 + 11 * (i : ℚ)) / 4096

lemma grid_cast (i : ℕ) : (grid i : ℝ) = (640 + 11 * (i : ℝ)) / 4096 := by
  simp [grid]

@[simp] lemma grid_zero : grid 0 = 5/32 := by norm_num [grid]
@[simp] lemma grid_last : grid 128 = 1/2 := by norm_num [grid]

lemma grid_monotone : Monotone (fun i => (grid i : ℝ)) := by
  intro i j hij
  change (grid i : ℝ) ≤ (grid j : ℝ)
  rw [grid_cast, grid_cast]
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith

lemma grid_cover :
    (⋃ i ∈ Finset.range 128, Ico (grid i : ℝ) (grid (i+1) : ℝ)) =
      Ico (5/32 : ℝ) (1/2 : ℝ) := by
  simpa only [grid_zero, grid_last, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
    biUnion_grid_Ico (fun i => (grid i : ℝ)) grid_monotone 128

lemma stable_l_pos {s l : ℝ} (hc : stableCritical s l) : 0 < l := by
  exact lt_of_lt_of_le (by norm_num) hc.2.1.1

lemma deletion_b_gt_grid_zero {s l : ℝ} (hc : stableCritical s l)
    {p : Param} (hp : p ∈ stableDeletion s l) : (5 : ℝ)/32 < p.2 := by
  have hs : (5 : ℝ)/32 < s := lt_of_lt_of_le (by norm_num) hc.1.1
  by_contra hb
  have hbs : p.2 ≤ s := (le_of_not_gt hb).trans hs.le
  have hgap := below_square_nonneg (stable_l_pos hc) hc.2.2.1 hp.1.1
    (hp.1.1.trans hp.1.2.1) (hp.1.2.1.trans hbs) hbs
  exact not_lt_of_ge hgap hp.2

lemma measurableSet_inner (b0 b1 : ℚ) (r : Row) : MeasurableSet (inner b0 b1 r) := by
  by_cases hi : r.hasInner = true
  · simp only [N15Bridge.inner, hi, ite_true]
    apply measurableSet_strip <;> unfold line affineLine <;> fun_prop
  · simp [N15Bridge.inner, hi]

lemma measurableSet_outer (b0 b1 : ℚ) (r : Row) : MeasurableSet (outer b0 b1 r) := by
  unfold outer
  apply measurableSet_strip <;> unfold line affineLine <;> fun_prop

lemma inner_bmem {b0 b1 : ℚ} {r : Row} {p : Param} (hp : p ∈ inner b0 b1 r) :
    p.2 ∈ Ico (b0 : ℝ) (b1 : ℝ) := by
  by_cases hi : r.hasInner = true
  · simp only [N15Bridge.inner, hi, ite_true] at hp
    exact hp.1
  · simp [N15Bridge.inner, hi] at hp

lemma innerWeight_nonneg {b0 b1 : ℚ} {r : Row} (h : RowBounds b0 b1 r) :
    0 ≤ innerWeight b0 b1 r := by
  by_cases hi : r.hasInner = true
  · simp only [innerWeight, hi, ite_true]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr h.b_lt.le)
      (add_nonneg (sub_nonneg.mpr (h.inner0 hi).2.1)
        (sub_nonneg.mpr (h.inner1 hi).2.1))) (by norm_num)
  · simp [innerWeight, hi]

lemma outerWeight_nonneg {b0 b1 : ℚ} {r : Row} (h : RowBounds b0 b1 r) :
    0 ≤ outerWeight b0 b1 r := by
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr h.b_lt.le)
    (add_nonneg (sub_nonneg.mpr h.outer0) (sub_nonneg.mpr h.outer1))) (by norm_num)

lemma volume_inner_union (rows : ℕ → Row)
    (hbounds : ∀ i < 128, RowBounds (grid i) (grid (i+1)) (rows i)) :
    volume (⋃ i ∈ Finset.range 128, inner (grid i) (grid (i+1)) (rows i)) =
      ENNReal.ofReal ((∑ i ∈ Finset.range 128,
        innerWeight (grid i) (grid (i+1)) (rows i) : ℚ) : ℝ) := by
  rw [measure_biUnion_finset]
  · rw [Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro i hi
      exact volume_inner (hbounds i (Finset.mem_range.mp hi))
    · intro i hi
      exact_mod_cast innerWeight_nonneg (hbounds i (Finset.mem_range.mp hi))
  · intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp (pairwise_grid_Ico _ grid_monotone hij)
      (inner_bmem hp) (inner_bmem hq)
  · intro i _
    exact measurableSet_inner _ _ _

lemma volume_outer_union (rows : ℕ → Row)
    (hbounds : ∀ i < 128, RowBounds (grid i) (grid (i+1)) (rows i)) :
    volume (⋃ i ∈ Finset.range 128, outer (grid i) (grid (i+1)) (rows i)) =
      ENNReal.ofReal ((∑ i ∈ Finset.range 128,
        outerWeight (grid i) (grid (i+1)) (rows i) : ℚ) : ℝ) := by
  rw [measure_biUnion_finset]
  · rw [Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro i hi
      exact volume_outer (hbounds i (Finset.mem_range.mp hi))
    · intro i hi
      exact_mod_cast outerWeight_nonneg (hbounds i (Finset.mem_range.mp hi))
  · intro i hi j hj hij
    exact strip_disjoint_of_interval_disjoint
      (pairwise_grid_Ico _ grid_monotone hij)
  · intro i _
    exact measurableSet_outer _ _ _

/-- Kernel-checked geometry turns any sound row certificate into the exact
rational lower/upper area sandwich, without a numerical integration assumption. -/
lemma area_sandwich_at (rows : ℕ → Row)
    (hbounds : ∀ i < 128, RowBounds (grid i) (grid (i+1)) (rows i))
    {s l : ℝ} (hc : stableCritical s l)
    (hfences : ∀ i < 128, RowFences s l (grid i) (grid (i+1)) (rows i)) :
    ENNReal.ofReal ((∑ i ∈ Finset.range 128,
      innerWeight (grid i) (grid (i+1)) (rows i) : ℚ) : ℝ) ≤
        volume (stableDeletion s l) ∧
    volume (stableDeletion s l) ≤
      ENNReal.ofReal ((∑ i ∈ Finset.range 128,
        outerWeight (grid i) (grid (i+1)) (rows i) : ℚ) : ℝ) := by
  constructor
  · rw [← volume_inner_union rows hbounds]
    apply measure_mono
    intro p hp
    obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp hp
    exact inner_subset (stable_l_pos hc) (hbounds i (Finset.mem_range.mp hi))
      (hfences i (Finset.mem_range.mp hi)) hp
  · rw [← volume_stableDeletion_cut_below s l, ← volume_outer_union rows hbounds]
    apply measure_mono
    intro p hp
    have hb : p.2 ∈ ⋃ i ∈ Finset.range 128,
        Ico (grid i : ℝ) (grid (i+1) : ℝ) := by
      rw [grid_cover]
      exact ⟨(deletion_b_gt_grid_zero hc hp.1).le, hp.2⟩
    obtain ⟨i, hi, hb⟩ := mem_iUnion₂.mp hb
    exact mem_iUnion₂.mpr ⟨i, hi, deletion_slice_subset_outer (stable_l_pos hc)
      (hfences i (Finset.mem_range.mp hi)) hp.1 hb⟩

lemma area_sandwich (rows : ℕ → Row)
    (hbounds : ∀ i < 128, RowBounds (grid i) (grid (i+1)) (rows i))
    (hfences : ∀ s l, stableCritical s l →
      ∀ i < 128, RowFences s l (grid i) (grid (i+1)) (rows i)) :
    ∀ s l, stableCritical s l →
      ENNReal.ofReal ((∑ i ∈ Finset.range 128,
        innerWeight (grid i) (grid (i+1)) (rows i) : ℚ) : ℝ) ≤
          volume (stableDeletion s l) ∧
      volume (stableDeletion s l) ≤
        ENNReal.ofReal ((∑ i ∈ Finset.range 128,
          outerWeight (grid i) (grid (i+1)) (rows i) : ℚ) : ℝ) := by
  intro s l hc
  exact area_sandwich_at rows hbounds hc (hfences s l hc)

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Aggregate
/- Exact rational affine-strip candidate data for PD-N15.
   The rational data below are replayed by the kernel, row by row.
   The data are untrusted until the Lean checker replay succeeds.
   Row i uses b0=5/32+11*i/4096 and b1=5/32+11*(i+1)/4096.
   Fields: outer-left endpoints, outer-right endpoints,
           inner-left endpoints, inner-right endpoints, hasInner. -/
namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Bridge

def Row000 : Row := ⟨21892236739/137438953472, 21523137987/137438953472, 175183351847/1099511627776, 172230561831/1099511627776, 0, 0, 0, 0, false⟩
def Row001 : Row := ⟨172112587669/1099511627776, 169159797653/1099511627776, 172303078059/1099511627776, 169350288043/1099511627776, 0, 0, 0, 0, false⟩
def Row002 : Row := ⟨84504135603/549755813888, 83027740595/549755813888, 169501814489/1099511627776, 166549024473/1099511627776, 0, 0, 0, 0, false⟩
def Row003 : Row := ⟨83190882027/549755813888, 10220944651/68719476736, 83273985859/549755813888, 163805068723/1099511627776, 166439396057/1099511627776, 81796373209/549755813888, 166490339715/1099511627776, 163747436721/1099511627776, true⟩
def Row004 : Row := ⟨163541412419/1099511627776, 160729690613/1099511627776, 163798770721/1099511627776, 161122441037/1099511627776, 5112076513/34359738368, 80387363305/549755813888, 40938433681/274877906944, 10067337815/68719476736, true⟩
def Row005 : Row := ⟨40182787691/274877906944, 78976862657/549755813888, 80560490443/549755813888, 19813605843/137438953472, 160773266459/1099511627776, 9874740063/68719476736, 161078865191/1099511627776, 158466731049/1099511627776, true⟩
def Row006 : Row := ⟨157955387775/1099511627776, 77605822043/549755813888, 79253592141/549755813888, 155956983303/1099511627776, 78997089273/549755813888, 155250434857/1099511627776, 158468393511/1099511627776, 38979548133/274877906944, true⟩
def Row007 : Row := ⟨155212937111/1099511627776, 9531392305/68719476736, 155955690277/1099511627776, 153465268285/1099511627776, 155249141831/1099511627776, 2383413775/17179869184, 155919485557/1099511627776, 153429063565/1099511627776, true⟩
def Row008 : Row := ⟨76251600235/549755813888, 149825041119/1099511627776, 19183043087/137438953472, 151031649077/1099511627776, 76268779005/549755813888, 149859398659/1099511627776, 153429987155/1099511627776, 150997291537/1099511627776, true⟩
def Row009 : Row := ⟨149825964709/1099511627776, 73589869423/549755813888, 151030725487/1099511627776, 148653799029/1099511627776, 74929237535/549755813888, 147212249207/1099511627776, 75499107563/549755813888, 37155322167/274877906944, true⟩
def Row010 : Row := ⟨73590238859/549755813888, 144565632623/1099511627776, 148653060157/1099511627776, 18291254417/137438953472, 147211510335/1099511627776, 18074583155/137438953472, 37155506885/274877906944, 146299002719/1099511627776, true⟩
def Row011 : Row := ⟨144566186777/1099511627776, 141982183913/1099511627776, 73164740591/549755813888, 36014643717/274877906944, 72298055543/549755813888, 71006054111/549755813888, 146299556873/1099511627776, 72014325279/549755813888, true⟩
def Row012 : Row := ⟨4436966337/34359738368, 139429237327/1099511627776, 36014458999/274877906944, 70918672261/549755813888, 71005684675/549755813888, 139457683893/1099511627776, 72014694715/549755813888, 35452224489/274877906944, true⟩
def Row013 : Row := ⟨139429791481/1099511627776, 136905911873/1099511627776, 4432399699/34359738368, 139665084955/1099511627776, 139457129739/1099511627776, 136933250131/1099511627776, 70904726055/549755813888, 139637746697/1099511627776, true⟩
def Row014 : Row := ⟨136906281309/1099511627776, 134411708835/1099511627776, 139664715519/1099511627776, 68770119005/549755813888, 136932880695/1099511627776, 134438308221/1099511627776, 139638116133/1099511627776, 4297301207/34359738368, true⟩
def Row015 : Row := ⟨33603065747/274877906944, 131946511363/1099511627776, 8596230241/68719476736, 33865235687/274877906944, 134437754067/1099511627776, 131972002441/1099511627776, 68757096389/549755813888, 67717725835/549755813888, true⟩
def Row016 : Row := ⟨131946880799/1099511627776, 129509475779/1099511627776, 1058285729/8589934592, 66713070025/549755813888, 65985816503/549755813888, 129534227985/1099511627776, 67717910553/549755813888, 33350346961/274877906944, true⟩
def Row017 : Row := ⟨64755296441/549755813888, 31775267973/274877906944, 133425022947/1099511627776, 65716764235/549755813888, 64766555441/549755813888, 127123589891/1099511627776, 133402504947/1099511627776, 131411010471/1099511627776, true⟩
def Row018 : Row := ⟨31775267973/274877906944, 62359491833/549755813888, 65716764235/549755813888, 64741829993/549755813888, 127123589891/1099511627776, 124741501665/1099511627776, 131411010471/1099511627776, 64730570993/549755813888, true⟩
def Row019 : Row := ⟨31179789897/274877906944, 122364063829/1099511627776, 4046358877/34359738368, 15946747753/137438953472, 7796332859/68719476736, 122386229985/1099511627776, 32365329477/274877906944, 127551815869/1099511627776, true⟩
def Row020 : Row := ⟨122364433265/1099511627776, 30008975079/274877906944, 31893403147/274877906944, 125703267875/1099511627776, 122385860549/1099511627776, 7503582975/68719476736, 127552185305/1099511627776, 125681840591/1099511627776, true⟩
def Row021 : Row := ⟨15004533719/137438953472, 58866940141/549755813888, 125702898439/1099511627776, 123870549713/1099511627776, 30014239541/274877906944, 58877284347/549755813888, 125682210027/1099511627776, 123849861301/1099511627776, true⟩
def Row022 : Row := ⟨117734157359/1099511627776, 28864375515/274877906944, 30967568159/274877906944, 122074803865/1099511627776, 117754291617/1099511627776, 57738818159/549755813888, 61925069189/549755813888, 15256833701/137438953472, true⟩
def Row023 : Row := ⟨14432233937/137438953472, 113206550799/1099511627776, 61037217215/549755813888, 120314772563/1099511627776, 57738633441/549755813888, 113225946185/1099511627776, 122055039043/1099511627776, 120295377177/1099511627776, true⟩
def Row024 : Row := ⟨28301706969/274877906944, 110980451669/1099511627776, 60157247743/549755813888, 118589608275/1099511627776, 28306417277/274877906944, 110999292901/1099511627776, 60147827127/549755813888, 118570767043/1099511627776, true⟩
def Row025 : Row := ⟨55490364373/549755813888, 6798682257/68719476736, 59294665599/549755813888, 14612278143/137438953472, 6937438489/68719476736, 108797203191/1099511627776, 14821380515/137438953472, 58439969033/549755813888, true⟩
def Row026 : Row := ⟨108779193189/1099511627776, 106601572151/1099511627776, 116897948067/1099511627776, 57619833251/549755813888, 54398463057/549755813888, 26654826269/274877906944, 116880215143/1099511627776, 115221933577/1099511627776, true⟩
def Row027 : Row := ⟨26650462307/274877906944, 104448056503/1099511627776, 115239389425/1099511627776, 56806505347/549755813888, 106619027999/1099511627776, 52232617637/549755813888, 57611105327/549755813888, 28398957981/274877906944, true⟩
def Row028 : Row := ⟨104448241221/1099511627776, 25579480497/274877906944, 14201603247/137438953472, 112017461737/1099511627776, 26116262639/274877906944, 51167365661/549755813888, 56798008321/549755813888, 112000652403/1099511627776, true⟩
def Row029 : Row := ⟨102318199065/1099511627776, 100211006737/1099511627776, 28004296165/274877906944, 55225989137/549755813888, 102334454245/1099511627776, 50113630959/549755813888, 14000116185/137438953472, 110435723093/1099511627776, true⟩
def Row030 : Row := ⟨50105641907/549755813888, 49063439913/549755813888, 110451701197/1099511627776, 54457913107/549755813888, 100226984841/1099511627776, 98142580853/1099511627776, 55218000085/549755813888, 108900125187/1099511627776, true⟩
def Row031 : Row := ⟨3066470767/34359738368, 96065118143/1099511627776, 13614455187/137438953472, 107408300225/1099511627776, 98142396135/1099511627776, 96080449735/1099511627776, 108900309905/1099511627776, 53696484317/549755813888, true⟩
def Row032 : Row := ⟨96065302861/1099511627776, 47012745455/549755813888, 107408115507/1099511627776, 105928537669/1099511627776, 96080265017/1099511627776, 94040453065/1099511627776, 107393153351/1099511627776, 105913575513/1099511627776, true⟩
def Row033 : Row := ⟨23506418907/274877906944, 46003841205/549755813888, 105928352951/1099511627776, 104475794401/1099511627776, 94040268347/1099511627776, 46011137565/549755813888, 105913760231/1099511627776, 52230600841/549755813888, true⟩
def Row034 : Row := ⟨92007959487/1099511627776, 90011476529/1099511627776, 104475517325/1099511627776, 51524629425/549755813888, 92021998053/1099511627776, 90025515095/1099511627776, 104461478759/1099511627776, 25758805071/274877906944, true⟩
def Row035 : Row := ⟨90011661247/1099511627776, 88036387139/1099511627776, 25762268533/274877906944, 50824210153/549755813888, 90025330377/1099511627776, 88050056269/1099511627776, 51517702501/549755813888, 101634751177/1099511627776, true⟩
def Row036 : Row := ⟨88036571857/1099511627776, 43041106043/549755813888, 25412058897/274877906944, 100272513695/1099511627776, 88049871551/1099511627776, 86095511779/1099511627776, 50817467947/549755813888, 50129607001/549755813888, true⟩
def Row037 : Row := ⟨21520599201/274877906944, 84148663591/1099511627776, 50136164489/549755813888, 98920887987/1099511627776, 86095327061/1099511627776, 84161593849/1099511627776, 1566553105/17179869184, 49453978865/549755813888, true⟩
def Row038 : Row := ⟨42074377975/549755813888, 41117684049/549755813888, 24730198907/274877906944, 48796502613/549755813888, 42080750745/549755813888, 41124056819/549755813888, 98908050089/1099511627776, 48790129843/549755813888, true⟩
def Row039 : Row := ⟨5139722051/68719476736, 40171117779/549755813888, 24398205127/274877906944, 96288070173/1099511627776, 10280991115/137438953472, 40177305831/549755813888, 24395111101/274877906944, 96275694069/1099511627776, true⟩
def Row040 : Row := ⟨20085605069/274877906944, 78468905135/1099511627776, 96287885455/1099511627776, 47502791793/549755813888, 1255537921/17179869184, 78480911803/1099511627776, 96275878787/1099511627776, 47496788459/549755813888, true⟩
def Row041 : Row := ⟨78469278969/1099511627776, 76615303621/1099511627776, 11875651219/137438953472, 11718097855/137438953472, 78480537969/1099511627776, 76626562621/1099511627776, 2968560961/34359738368, 732293155/8589934592, true⟩
def Row042 : Row := ⟨76615303621/1099511627776, 74780611765/1099511627776, 11718097855/137438953472, 92505674675/1099511627776, 76626562621/1099511627776, 37395935383/549755813888, 732293155/8589934592, 92494415675/1099511627776, true⟩
def Row043 : Row := ⟨37390349863/549755813888, 1140078765/17179869184, 46252793357/549755813888, 2852726801/34359738368, 74791782805/1099511627776, 72976124039/1099511627776, 23123625909/274877906944, 45638087277/549755813888, true⟩
def Row044 : Row := ⟨72965179499/1099511627776, 71168309199/1099511627776, 45643559547/549755813888, 90089045267/1099511627776, 18243996375/274877906944, 1112173675/17179869184, 91276313093/1099511627776, 90078239265/1099511627776, true⟩
def Row045 : Row := ⟨35584223869/549755813888, 34695063473/549755813888, 11261113341/137438953472, 22227644869/274877906944, 35589488331/549755813888, 69400655871/1099511627776, 22519594451/274877906944, 88900050551/1099511627776, true⟩
def Row046 : Row := ⟨69390265485/1099511627776, 1056722825/17179869184, 88910440937/1099511627776, 1371115095/17179869184, 17350129333/274877906944, 8455064081/137438953472, 44450094545/549755813888, 87741114233/1099511627776, true⟩
def Row047 : Row := ⟨67630399339/1099511627776, 32944241407/549755813888, 43875613771/549755813888, 21652731195/274877906944, 67640374109/1099511627776, 65898457585/1099511627776, 87741252771/1099511627776, 86600950009/1099511627776, true⟩
def Row048 : Row := ⟨65888621353/1099511627776, 64164570395/1099511627776, 86610786241/1099511627776, 85488788561/1099511627776, 32949159523/549755813888, 64174268089/1099511627776, 21650272137/274877906944, 85479090867/1099511627776, true⟩
def Row049 : Row := ⟨32082331377/549755813888, 31229130017/549755813888, 42744348101/549755813888, 21096137327/274877906944, 32087087865/549755813888, 62467773009/1099511627776, 42739591613/549755813888, 21093759083/274877906944, true⟩
def Row050 : Row := ⟨62458352393/1099511627776, 60769385751/1099511627776, 84384456949/1099511627776, 83297718723/1099511627776, 31233840325/549755813888, 60778714009/1099511627776, 84375128691/1099511627776, 41644195233/549755813888, true⟩
def Row051 : Row := ⟨60769431931/1099511627776, 59097694301/1099511627776, 2603052267/34359738368, 82227912527/1099511627776, 30389333915/549755813888, 59106930199/1099511627776, 83288436645/1099511627776, 20554669157/274877906944, true⟩
def Row052 : Row := ⟨14774446665/274877906944, 28721537991/549755813888, 10278477521/137438953472, 20293654765/274877906944, 3694177365/68719476736, 57452127163/1099511627776, 82218768987/1099511627776, 81165567879/1099511627776, true⟩
def Row053 : Row := ⟨28721561081/549755813888, 55805241313/1099511627776, 81174572881/1099511627776, 5008595129/68719476736, 57452080983/1099511627776, 55814200135/1099511627776, 81165614059/1099511627776, 80128563243/1099511627776, true⟩
def Row054 : Row := ⟨55805287493/1099511627776, 6773005527/137438953472, 80137475885/1099511627776, 79116176967/1099511627776, 13953538489/274877906944, 27096455339/549755813888, 40064304711/549755813888, 9888413813/137438953472, true⟩
def Row055 : Row := ⟨54184090395/1099511627776, 26289648615/549755813888, 19779032697/274877906944, 9763774395/137438953472, 54192864499/1099511627776, 26294035667/549755813888, 19776839171/274877906944, 76270919/1073741824, true⟩
def Row056 : Row := ⟨26289671705/549755813888, 50990817637/1099511627776, 19527537245/274877906944, 38559598697/549755813888, 52588025155/1099511627776, 50999499381/1099511627776, 78101467235/1099511627776, 77110515649/1099511627776, true⟩
def Row057 : Row := ⟨6373857977/137438953472, 12354606849/274877906944, 38559575607/549755813888, 76142813373/1099511627776, 25499726601/549755813888, 49427016781/1099511627776, 19277640457/274877906944, 76134223987/1099511627776, true⟩
def Row058 : Row := ⟨49418473575/1099511627776, 47861953097/1099511627776, 76142767193/1099511627776, 75180681359/1099511627776, 24713485301/549755813888, 11967612531/274877906944, 38067135083/549755813888, 18793046083/274877906944, true⟩
def Row059 : Row := ⟨47861999277/1099511627776, 46321225913/1099511627776, 75180635179/1099511627776, 74232447793/1099511627776, 47870403945/1099511627776, 46329630581/1099511627776, 75172230511/1099511627776, 74224043125/1099511627776, true⟩
def Row060 : Row := ⟨11580318023/274877906944, 44796081551/1099511627776, 37116200807/549755813888, 73297766931/1099511627776, 46329584401/1099511627776, 11201098465/274877906944, 74224089305/1099511627776, 36644727311/549755813888, true⟩
def Row061 : Row := ⟨22398063865/549755813888, 43286360219/1099511627776, 73297720751/1099511627776, 36188150241/549755813888, 1400135865/34359738368, 43294580169/1099511627776, 73289500801/1099511627776, 18092020133/274877906944, true⟩
def Row062 : Row := ⟨43286406399/1099511627776, 41791906589/1099511627776, 36188127151/549755813888, 8933464659/137438953472, 21647266995/549755813888, 10450008545/274877906944, 72368126711/1099511627776, 71459589681/1099511627776, true⟩
def Row063 : Row := ⟨326499631/8589934592, 20156284883/549755813888, 17866917773/274877906944, 35285846453/549755813888, 1306249625/34359738368, 40320604997/1099511627776, 17864908965/274877906944, 35281828837/549755813888, true⟩
def Row064 : Row := ⟨40312615945/1099511627776, 19424101631/549755813888, 35285823363/549755813888, 69687909445/1099511627776, 20160279409/549755813888, 38856146135/1099511627776, 70563703853/1099511627776, 17419991643/274877906944, true⟩
def Row065 : Row := ⟨19424101631/549755813888, 37398618801/1099511627776, 69687909445/1099511627776, 68816101271/1099511627776, 38856146135/1099511627776, 18703280837/549755813888, 17419991643/274877906944, 34404079199/549755813888, true⟩
def Row066 : Row := ⟨9349666245/274877906944, 35963771011/1099511627776, 68816055091/1099511627776, 67955870061/1099511627776, 18703257747/549755813888, 35971621525/1099511627776, 68808204577/1099511627776, 67948019547/1099511627776, true⟩
def Row067 : Row := ⟨35963817191/1099511627776, 17271740173/549755813888, 33977911941/549755813888, 2097092549/34359738368, 17985787673/549755813888, 34551238501/1099511627776, 67948065727/1099511627776, 16774800853/274877906944, true⟩
def Row068 : Row := ⟨34543526525/1099511627776, 33137617787/1099511627776, 16776728847/274877906944, 33134540301/549755813888, 34551192321/1099511627776, 33145283583/1099511627776, 8387406199/137438953472, 33130707403/549755813888, true⟩
def Row069 : Row := ⟨33137617787/1099511627776, 7936503123/274877906944, 33134540301/549755813888, 8180247889/137438953472, 33145283583/1099511627776, 1984604893/68719476736, 33130707403/549755813888, 16358579329/274877906944, true⟩
def Row070 : Row := ⟨31746058671/1099511627776, 15184318253/549755813888, 16360484233/274877906944, 16156322795/274877906944, 7938408027/274877906944, 30376209943/1099511627776, 65434363495/1099511627776, 64617717743/1099511627776, true⟩
def Row071 : Row := ⟨15184341343/549755813888, 29005327703/1099511627776, 64625245001/1099511627776, 63818769825/1099511627776, 7594040941/274877906944, 29012808781/1099511627776, 32308881961/549755813888, 63811288747/1099511627776, true⟩
def Row072 : Row := ⟨14502686941/549755813888, 13827987255/549755813888, 31909361823/549755813888, 63022142011/1099511627776, 14506381301/549755813888, 13831681615/549755813888, 63811334927/1099511627776, 15753688323/274877906944, true⟩
def Row073 : Row := ⟨13827987255/549755813888, 13160211787/549755813888, 63022142011/1099511627776, 31117590369/549755813888, 13831681615/549755813888, 26327812293/1099511627776, 15753688323/274877906944, 62227792019/1099511627776, true⟩
def Row074 : Row := ⟨26320469753/1099511627776, 12499332249/549755813888, 62235134559/1099511627776, 61457524059/1099511627776, 26327766113/1099511627776, 12502980429/549755813888, 62227838199/1099511627776, 61450227699/1099511627776, true⟩
def Row075 : Row := ⟨12499332249/549755813888, 11845253311/549755813888, 61457524059/1099511627776, 7586124759/137438953472, 12502980429/549755813888, 11848901491/549755813888, 61450227699/1099511627776, 3792606357/68719476736, true⟩
def Row076 : Row := ⟨23690552801/1099511627776, 22395948495/1099511627776, 60688951893/1099511627776, 7491155903/137438953472, 23697756803/1099511627776, 1400197031/68719476736, 15170436973/274877906944, 29961021611/549755813888, true⟩
def Row077 : Row := ⟨22395948495/1099511627776, 21114808481/1099511627776, 7491155903/137438953472, 59178103483/1099511627776, 1400197031/68719476736, 10561006241/549755813888, 29961021611/549755813888, 29585449741/549755813888, true⟩
def Row078 : Row := ⟨5278713665/274877906944, 9923547123/549755813888, 7397257163/137438953472, 29217608325/549755813888, 10560983151/549755813888, 310221967/17179869184, 29585472831/549755813888, 3651756563/68719476736, true⟩
def Row079 : Row := ⟨9923547123/549755813888, 9296316691/549755813888, 29217608325/549755813888, 57700423527/1099511627776, 310221967/17179869184, 18599745025/1099511627776, 3651756563/68719476736, 57693311885/1099511627776, true⟩
def Row080 : Row := ⟨9296339781/549755813888, 4337860727/274877906944, 14425094337/274877906944, 3560836139/68719476736, 18599698845/1099511627776, 17358462191/1099511627776, 3605834879/68719476736, 56966358941/1099511627776, true⟩
def Row081 : Row := ⟨4337860727/274877906944, 16123359901/1099511627776, 3560836139/68719476736, 56253921333/1099511627776, 17358462191/1099511627776, 16130379185/1099511627776, 56966358941/1099511627776, 28123451025/549755813888, true⟩
def Row082 : Row := ⟨16123406081/1099511627776, 931775689/68719476736, 56253875153/1099511627776, 55541710227/1099511627776, 16130333005/1099511627776, 14915337949/1099511627776, 56246948229/1099511627776, 55534783303/1099511627776, true⟩
def Row083 : Row := ⟨931775689/68719476736, 6853221585/549755813888, 55541710227/1099511627776, 27418294115/549755813888, 14915337949/1099511627776, 6856685047/549755813888, 55534783303/1099511627776, 27414830653/549755813888, true⟩
def Row084 : Row := ⟨6853221585/549755813888, 6258723411/549755813888, 27418294115/549755813888, 54138261089/1099511627776, 6856685047/549755813888, 6262186873/549755813888, 27414830653/549755813888, 54131334165/1099511627776, true⟩
def Row085 : Row := ⟨6258723411/549755813888, 11341371443/1099511627776, 54138261089/1099511627776, 53446481417/1099511627776, 6262186873/549755813888, 11348298367/1099511627776, 54131334165/1099511627776, 53439554493/1099511627776, true⟩
def Row086 : Row := ⟨5670708811/549755813888, 5089108977/549755813888, 26723217619/549755813888, 6595119507/137438953472, 2837063047/274877906944, 10185052519/1099511627776, 1669987521/34359738368, 26377060745/549755813888, true⟩
def Row087 : Row := ⟨5089108977/549755813888, 9027854147/1099511627776, 6595119507/137438953472, 52081530505/1099511627776, 10185052519/1099511627776, 1129336089/137438953472, 26377060745/549755813888, 52074695939/1099511627776, true⟩
def Row088 : Row := ⟨9027854147/1099511627776, 1972572975/274877906944, 52081530505/1099511627776, 51407911553/1099511627776, 1129336089/137438953472, 7897126465/1099511627776, 52074695939/1099511627776, 12850269247/274877906944, true⟩
def Row089 : Row := ⟨1972572975/274877906944, 6765502617/1099511627776, 51407911553/1099511627776, 50739851697/1099511627776, 7897126465/1099511627776, 3386168591/549755813888, 12850269247/274877906944, 12683254283/274877906944, true⟩
def Row090 : Row := ⟨6765502617/1099511627776, 1413365893/274877906944, 50739851697/1099511627776, 50077102649/1099511627776, 3386168591/549755813888, 5660298137/1099511627776, 12683254283/274877906944, 50070268083/1099511627776, true⟩
def Row091 : Row := ⟨706688719/137438953472, 4554204271/1099511627776, 50077056469/1099511627776, 49419368837/1099511627776, 2830125979/549755813888, 2280473239/549755813888, 50070314263/1099511627776, 49412626631/1099511627776, true⟩
def Row092 : Row := ⟨4554204271/1099511627776, 1733810965/549755813888, 49419368837/1099511627776, 12191622949/274877906944, 2280473239/549755813888, 3474364137/1099511627776, 49412626631/1099511627776, 24379874795/549755813888, true⟩
def Row093 : Row := ⟨1733810965/549755813888, 2393758765/1099511627776, 12191622949/274877906944, 24059086371/549755813888, 3474364137/1099511627776, 2400500971/1099511627776, 24379874795/549755813888, 48111430535/1099511627776, true⟩
def Row094 : Row := ⟨2393758765/1099511627776, 1332617503/1099511627776, 24059086371/549755813888, 47474156935/1099511627776, 2400500971/1099511627776, 1339359709/1099511627776, 48111430535/1099511627776, 47467414729/1099511627776, true⟩
def Row095 : Row := ⟨1332617503/1099511627776, 142103907/549755813888, 47474156935/1099511627776, 23417093563/549755813888, 1339359709/1099511627776, 72737505/274877906944, 47467414729/1099511627776, 5853430615/137438953472, true⟩
def Row096 : Row := ⟨0, 0, 46831797337/1099511627776, 46195613377/1099511627776, 288560231/1099511627776, 981315/1099511627776, 11707458677/274877906944, 11548412687/274877906944, true⟩
def Row097 : Row := ⟨0, 0, 11548886027/274877906944, 45562882539/1099511627776, 0, 0, 46193720017/1099511627776, 2847566153/68719476736, true⟩
def Row098 : Row := ⟨0, 0, 11390700431/274877906944, 44933395349/1099511627776, 0, 0, 22780569631/549755813888, 22465866443/549755813888, true⟩
def Row099 : Row := ⟨0, 0, 175520805/4294967296, 44306903509/1099511627776, 0, 0, 11232950539/274877906944, 44305379585/1099511627776, true⟩
def Row100 : Row := ⟨0, 0, 44306828467/1099511627776, 21841556821/549755813888, 0, 0, 44305454627/1099511627776, 43681739801/1099511627776, true⟩
def Row101 : Row := ⟨0, 0, 43683044373/1099511627776, 43061756055/1099511627776, 0, 0, 21840904535/549755813888, 43060520753/1099511627776, true⟩
def Row102 : Row := ⟨0, 0, 43061675241/1099511627776, 42442526481/1099511627776, 0, 0, 43060601567/1099511627776, 42441452807/1099511627776, true⟩
def Row103 : Row := ⟨0, 0, 2652653215/68719476736, 5228143625/137438953472, 0, 0, 42441527849/1099511627776, 41824225409/1099511627776, true⟩
def Row104 : Row := ⟨0, 0, 20912534093/549755813888, 41209311935/1099511627776, 0, 0, 41824306223/1099511627776, 41208549973/1099511627776, true⟩
def Row105 : Row := ⟨0, 0, 41209231121/1099511627776, 40594713383/1099511627776, 0, 0, 41208630787/1099511627776, 5074264131/137438953472, true⟩
def Row106 : Row := ⟨0, 0, 20297314841/549755813888, 4997629317/137438953472, 0, 0, 40594196749/1099511627776, 39980601603/1099511627776, true⟩
def Row107 : Row := ⟨0, 0, 39980946507/1099511627776, 39367949045/1099511627776, 0, 0, 1249396551/34359738368, 39367692171/1099511627776, true⟩
def Row108 : Row := ⟨0, 0, 19683930147/549755813888, 38755125815/1099511627776, 0, 0, 19683890461/549755813888, 38755046443/1099511627776, true⟩
def Row109 : Row := ⟨0, 0, 19377584915/549755813888, 38142352969/1099511627776, 0, 0, 9688750607/274877906944, 1191943299/34359738368, true⟩
def Row110 : Row := ⟨0, 0, 38142445191/1099511627776, 18764594495/549755813888, 0, 0, 19071046673/549755813888, 37528837145/1099511627776, true⟩
def Row111 : Row := ⟨0, 0, 37529293031/1099511627776, 9228806979/274877906944, 0, 0, 2345545819/68719476736, 9228666997/274877906944, true⟩
def Row112 : Row := ⟨0, 0, 18457667353/549755813888, 18150038695/549755813888, 0, 0, 18457280599/549755813888, 36299303883/1099511627776, true⟩
def Row113 : Row := ⟨0, 0, 18150090647/549755813888, 17841666789/549755813888, 0, 0, 36299199979/1099511627776, 35682352263/1099511627776, true⟩
def Row114 : Row := ⟨0, 0, 35683449027/1099511627776, 17532298245/549755813888, 0, 0, 17841118407/549755813888, 35063384277/1099511627776, true⟩
def Row115 : Row := ⟨0, 0, 4383086759/137438953472, 34443404639/1099511627776, 0, 0, 4382910837/137438953472, 34441997263/1099511627776, true⟩
def Row116 : Row := ⟨0, 0, 34443543727/1099511627776, 33819366101/1099511627776, 0, 0, 34441858175/1099511627776, 33817680549/1099511627776, true⟩
def Row117 : Row := ⟨0, 0, 33819493095/1099511627776, 8297988757/274877906944, 0, 0, 33817553555/1099511627776, 33190015489/1099511627776, true⟩
def Row118 : Row := ⟨0, 0, 33192093567/1099511627776, 4070087495/137438953472, 0, 0, 16594938475/549755813888, 32558483343/1099511627776, true⟩
def Row119 : Row := ⟨0, 0, 16280419249/549755813888, 15962534645/549755813888, 0, 0, 32558344805/1099511627776, 7980643899/274877906944, true⟩
def Row120 : Row := ⟨0, 0, 31925219373/1099511627776, 7821131801/274877906944, 0, 0, 31922425513/1099511627776, 977554167/34359738368, true⟩
def Row121 : Row := ⟨0, 0, 31284700377/1099511627776, 30638507991/1099511627776, 0, 0, 31281560171/1099511627776, 30635367785/1099511627776, true⟩
def Row122 : Row := ⟨0, 0, 7659667405/274877906944, 14993183479/549755813888, 0, 0, 30635206157/1099511627776, 3747862937/137438953472, true⟩
def Row123 : Row := ⟨0, 0, 29986528587/1099511627776, 14663734767/549755813888, 0, 0, 7495685467/274877906944, 29323682815/1099511627776, true⟩
def Row124 : Row := ⟨0, 0, 29327677341/1099511627776, 28661176063/1099511627776, 0, 0, 29323475007/1099511627776, 895530429/34359738368, true⟩
def Row125 : Row := ⟨0, 0, 28661360781/1099511627776, 3498335949/137438953472, 0, 0, 28656789011/1099511627776, 13991057911/549755813888, true⟩
def Row126 : Row := ⟨0, 0, 3498361925/137438953472, 27303272083/1099511627776, 0, 0, 13990954007/549755813888, 27298284697/1099511627776, true⟩
def Row127 : Row := ⟨0, 0, 6825875745/274877906944, 26610097447/1099511627776, 0, 0, 3412256725/137438953472, 13302324133/549755813888, true⟩

def list128Row : List Row := [
  Row000, Row001, Row002, Row003, Row004, Row005, Row006, Row007,
  Row008, Row009, Row010, Row011, Row012, Row013, Row014, Row015,
  Row016, Row017, Row018, Row019, Row020, Row021, Row022, Row023,
  Row024, Row025, Row026, Row027, Row028, Row029, Row030, Row031,
  Row032, Row033, Row034, Row035, Row036, Row037, Row038, Row039,
  Row040, Row041, Row042, Row043, Row044, Row045, Row046, Row047,
  Row048, Row049, Row050, Row051, Row052, Row053, Row054, Row055,
  Row056, Row057, Row058, Row059, Row060, Row061, Row062, Row063,
  Row064, Row065, Row066, Row067, Row068, Row069, Row070, Row071,
  Row072, Row073, Row074, Row075, Row076, Row077, Row078, Row079,
  Row080, Row081, Row082, Row083, Row084, Row085, Row086, Row087,
  Row088, Row089, Row090, Row091, Row092, Row093, Row094, Row095,
  Row096, Row097, Row098, Row099, Row100, Row101, Row102, Row103,
  Row104, Row105, Row106, Row107, Row108, Row109, Row110, Row111,
  Row112, Row113, Row114, Row115, Row116, Row117, Row118, Row119,
  Row120, Row121, Row122, Row123, Row124, Row125, Row126, Row127
]

-- Exact sum of inner weights: 35413196783283/4503599627370496
-- Exact sum of outer weights: 70905500446143/9007199254740992
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Bridge
/- Kernel replay preparation for the frozen tight 128-row certificate.
   Each numerical row is checked independently to bound kernel memory.
-/
namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Aggregate
open FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Bridge

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked000 : checkRow (grid 0) (grid 1) Row000 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked001 : checkRow (grid 1) (grid 2) Row001 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked002 : checkRow (grid 2) (grid 3) Row002 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked003 : checkRow (grid 3) (grid 4) Row003 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked004 : checkRow (grid 4) (grid 5) Row004 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked005 : checkRow (grid 5) (grid 6) Row005 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked006 : checkRow (grid 6) (grid 7) Row006 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked007 : checkRow (grid 7) (grid 8) Row007 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked008 : checkRow (grid 8) (grid 9) Row008 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked009 : checkRow (grid 9) (grid 10) Row009 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked010 : checkRow (grid 10) (grid 11) Row010 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked011 : checkRow (grid 11) (grid 12) Row011 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked012 : checkRow (grid 12) (grid 13) Row012 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked013 : checkRow (grid 13) (grid 14) Row013 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked014 : checkRow (grid 14) (grid 15) Row014 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked015 : checkRow (grid 15) (grid 16) Row015 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked016 : checkRow (grid 16) (grid 17) Row016 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked017 : checkRow (grid 17) (grid 18) Row017 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked018 : checkRow (grid 18) (grid 19) Row018 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked019 : checkRow (grid 19) (grid 20) Row019 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked020 : checkRow (grid 20) (grid 21) Row020 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked021 : checkRow (grid 21) (grid 22) Row021 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked022 : checkRow (grid 22) (grid 23) Row022 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked023 : checkRow (grid 23) (grid 24) Row023 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked024 : checkRow (grid 24) (grid 25) Row024 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked025 : checkRow (grid 25) (grid 26) Row025 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked026 : checkRow (grid 26) (grid 27) Row026 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked027 : checkRow (grid 27) (grid 28) Row027 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked028 : checkRow (grid 28) (grid 29) Row028 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked029 : checkRow (grid 29) (grid 30) Row029 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked030 : checkRow (grid 30) (grid 31) Row030 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked031 : checkRow (grid 31) (grid 32) Row031 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked032 : checkRow (grid 32) (grid 33) Row032 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked033 : checkRow (grid 33) (grid 34) Row033 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked034 : checkRow (grid 34) (grid 35) Row034 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked035 : checkRow (grid 35) (grid 36) Row035 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked036 : checkRow (grid 36) (grid 37) Row036 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked037 : checkRow (grid 37) (grid 38) Row037 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked038 : checkRow (grid 38) (grid 39) Row038 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked039 : checkRow (grid 39) (grid 40) Row039 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked040 : checkRow (grid 40) (grid 41) Row040 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked041 : checkRow (grid 41) (grid 42) Row041 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked042 : checkRow (grid 42) (grid 43) Row042 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked043 : checkRow (grid 43) (grid 44) Row043 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked044 : checkRow (grid 44) (grid 45) Row044 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked045 : checkRow (grid 45) (grid 46) Row045 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked046 : checkRow (grid 46) (grid 47) Row046 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked047 : checkRow (grid 47) (grid 48) Row047 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked048 : checkRow (grid 48) (grid 49) Row048 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked049 : checkRow (grid 49) (grid 50) Row049 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked050 : checkRow (grid 50) (grid 51) Row050 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked051 : checkRow (grid 51) (grid 52) Row051 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked052 : checkRow (grid 52) (grid 53) Row052 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked053 : checkRow (grid 53) (grid 54) Row053 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked054 : checkRow (grid 54) (grid 55) Row054 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked055 : checkRow (grid 55) (grid 56) Row055 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked056 : checkRow (grid 56) (grid 57) Row056 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked057 : checkRow (grid 57) (grid 58) Row057 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked058 : checkRow (grid 58) (grid 59) Row058 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked059 : checkRow (grid 59) (grid 60) Row059 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked060 : checkRow (grid 60) (grid 61) Row060 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked061 : checkRow (grid 61) (grid 62) Row061 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked062 : checkRow (grid 62) (grid 63) Row062 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked063 : checkRow (grid 63) (grid 64) Row063 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked064 : checkRow (grid 64) (grid 65) Row064 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked065 : checkRow (grid 65) (grid 66) Row065 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked066 : checkRow (grid 66) (grid 67) Row066 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked067 : checkRow (grid 67) (grid 68) Row067 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked068 : checkRow (grid 68) (grid 69) Row068 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked069 : checkRow (grid 69) (grid 70) Row069 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked070 : checkRow (grid 70) (grid 71) Row070 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked071 : checkRow (grid 71) (grid 72) Row071 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked072 : checkRow (grid 72) (grid 73) Row072 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked073 : checkRow (grid 73) (grid 74) Row073 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked074 : checkRow (grid 74) (grid 75) Row074 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked075 : checkRow (grid 75) (grid 76) Row075 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked076 : checkRow (grid 76) (grid 77) Row076 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked077 : checkRow (grid 77) (grid 78) Row077 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked078 : checkRow (grid 78) (grid 79) Row078 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked079 : checkRow (grid 79) (grid 80) Row079 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked080 : checkRow (grid 80) (grid 81) Row080 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked081 : checkRow (grid 81) (grid 82) Row081 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked082 : checkRow (grid 82) (grid 83) Row082 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked083 : checkRow (grid 83) (grid 84) Row083 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked084 : checkRow (grid 84) (grid 85) Row084 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked085 : checkRow (grid 85) (grid 86) Row085 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked086 : checkRow (grid 86) (grid 87) Row086 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked087 : checkRow (grid 87) (grid 88) Row087 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked088 : checkRow (grid 88) (grid 89) Row088 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked089 : checkRow (grid 89) (grid 90) Row089 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked090 : checkRow (grid 90) (grid 91) Row090 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked091 : checkRow (grid 91) (grid 92) Row091 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked092 : checkRow (grid 92) (grid 93) Row092 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked093 : checkRow (grid 93) (grid 94) Row093 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked094 : checkRow (grid 94) (grid 95) Row094 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked095 : checkRow (grid 95) (grid 96) Row095 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked096 : checkRow (grid 96) (grid 97) Row096 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked097 : checkRow (grid 97) (grid 98) Row097 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked098 : checkRow (grid 98) (grid 99) Row098 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked099 : checkRow (grid 99) (grid 100) Row099 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked100 : checkRow (grid 100) (grid 101) Row100 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked101 : checkRow (grid 101) (grid 102) Row101 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked102 : checkRow (grid 102) (grid 103) Row102 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked103 : checkRow (grid 103) (grid 104) Row103 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked104 : checkRow (grid 104) (grid 105) Row104 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked105 : checkRow (grid 105) (grid 106) Row105 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked106 : checkRow (grid 106) (grid 107) Row106 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked107 : checkRow (grid 107) (grid 108) Row107 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked108 : checkRow (grid 108) (grid 109) Row108 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked109 : checkRow (grid 109) (grid 110) Row109 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked110 : checkRow (grid 110) (grid 111) Row110 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked111 : checkRow (grid 111) (grid 112) Row111 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked112 : checkRow (grid 112) (grid 113) Row112 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked113 : checkRow (grid 113) (grid 114) Row113 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked114 : checkRow (grid 114) (grid 115) Row114 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked115 : checkRow (grid 115) (grid 116) Row115 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked116 : checkRow (grid 116) (grid 117) Row116 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked117 : checkRow (grid 117) (grid 118) Row117 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked118 : checkRow (grid 118) (grid 119) Row118 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked119 : checkRow (grid 119) (grid 120) Row119 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked120 : checkRow (grid 120) (grid 121) Row120 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked121 : checkRow (grid 121) (grid 122) Row121 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked122 : checkRow (grid 122) (grid 123) Row122 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked123 : checkRow (grid 123) (grid 124) Row123 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked124 : checkRow (grid 124) (grid 125) Row124 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked125 : checkRow (grid 125) (grid 126) Row125 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked126 : checkRow (grid 126) (grid 127) Row126 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem checked127 : checkRow (grid 127) (grid 128) Row127 = true := by
  decide +kernel

def rows (i : ℕ) : Row := (list128Row[i]?).getD Row000

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem all_checked_fin : ∀ i : Fin 128,
    checkRow (grid i.val) (grid (i.val + 1)) (rows i.val) = true := by
  intro i
  fin_cases i
  · exact checked000
  · exact checked001
  · exact checked002
  · exact checked003
  · exact checked004
  · exact checked005
  · exact checked006
  · exact checked007
  · exact checked008
  · exact checked009
  · exact checked010
  · exact checked011
  · exact checked012
  · exact checked013
  · exact checked014
  · exact checked015
  · exact checked016
  · exact checked017
  · exact checked018
  · exact checked019
  · exact checked020
  · exact checked021
  · exact checked022
  · exact checked023
  · exact checked024
  · exact checked025
  · exact checked026
  · exact checked027
  · exact checked028
  · exact checked029
  · exact checked030
  · exact checked031
  · exact checked032
  · exact checked033
  · exact checked034
  · exact checked035
  · exact checked036
  · exact checked037
  · exact checked038
  · exact checked039
  · exact checked040
  · exact checked041
  · exact checked042
  · exact checked043
  · exact checked044
  · exact checked045
  · exact checked046
  · exact checked047
  · exact checked048
  · exact checked049
  · exact checked050
  · exact checked051
  · exact checked052
  · exact checked053
  · exact checked054
  · exact checked055
  · exact checked056
  · exact checked057
  · exact checked058
  · exact checked059
  · exact checked060
  · exact checked061
  · exact checked062
  · exact checked063
  · exact checked064
  · exact checked065
  · exact checked066
  · exact checked067
  · exact checked068
  · exact checked069
  · exact checked070
  · exact checked071
  · exact checked072
  · exact checked073
  · exact checked074
  · exact checked075
  · exact checked076
  · exact checked077
  · exact checked078
  · exact checked079
  · exact checked080
  · exact checked081
  · exact checked082
  · exact checked083
  · exact checked084
  · exact checked085
  · exact checked086
  · exact checked087
  · exact checked088
  · exact checked089
  · exact checked090
  · exact checked091
  · exact checked092
  · exact checked093
  · exact checked094
  · exact checked095
  · exact checked096
  · exact checked097
  · exact checked098
  · exact checked099
  · exact checked100
  · exact checked101
  · exact checked102
  · exact checked103
  · exact checked104
  · exact checked105
  · exact checked106
  · exact checked107
  · exact checked108
  · exact checked109
  · exact checked110
  · exact checked111
  · exact checked112
  · exact checked113
  · exact checked114
  · exact checked115
  · exact checked116
  · exact checked117
  · exact checked118
  · exact checked119
  · exact checked120
  · exact checked121
  · exact checked122
  · exact checked123
  · exact checked124
  · exact checked125
  · exact checked126
  · exact checked127

theorem all_checked (i : ℕ) (hi : i < 128) :
    checkRow (grid i) (grid (i + 1)) (rows i) = true :=
  all_checked_fin ⟨i, hi⟩

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Aggregate

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Aggregate
open N15Bridge

/-- Exact area of the union of certified inner strips. -/
def lowerArea : ℚ := ∑ i ∈ Finset.range 128, innerWeight (grid i) (grid (i+1)) (rows i)
/-- Exact area of the union of certified outer strips. -/
def upperArea : ℚ := ∑ i ∈ Finset.range 128, outerWeight (grid i) (grid (i+1)) (rows i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem lowerArea_eq : lowerArea = 35413196783283/4503599627370496 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem upperArea_eq : upperArea = 70905500446143/9007199254740992 := by
  decide +kernel

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N15Aggregate

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone.PhaseDiagram.Domain
open N15Bridge N15Aggregate

/-- Natural deletion area: exact rational strip replay and analytic measure sandwich. -/
theorem n15 : n15Spec := by
  intro s l hs
  obtain ⟨hlo,hhi⟩ := area_sandwich_at rows
    (fun i hi => (checkRow_sound (all_checked i hi)).1) hs
    (fun i hi => (checkRow_sound (all_checked i hi)).2 s l hs)
  change ENNReal.ofReal (lowerArea : ℝ) ≤ volume (stableDeletion s l) at hlo
  change volume (stableDeletion s l) ≤ ENNReal.ofReal (upperArea : ℝ) at hhi
  refine ⟨(ENNReal.ofReal_le_ofReal ?_).trans hlo,
    hhi.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [lowerArea_eq]
    norm_num
  · rw [upperArea_eq]
    norm_num

end FivePointMonotone.Solutions.PhaseDiagram.Domain
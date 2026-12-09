import FivePointMonotone.TaskStatements.PhaseDiagram.Domain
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

open scoped Topology ENNReal
open Set Filter MeasureTheory

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone.PhaseDiagram.Domain
noncomputable section
namespace A16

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

/-- A lower-product point below the square in both coordinates has strictly
larger energy whenever the square's radial derivative is nonpositive. -/
theorem below_square_gap {l s : ℝ} (hl : 0 < l) (hs : 0 < s)
    (hrad : 0 ≤ radial s l) {p : Param} (hp : triangle p)
    (hbs : p.2 ≤ s) (hz : z p < s^2) : 0 < diagonalGap l s p := by
  have has : p.1 < s := by
    rcases hp with ⟨ha, hab, hb⟩
    have hle : p.1 ≤ s := hab.trans hbs
    apply lt_of_le_of_ne hle
    intro heq
    have hbeq : p.2 = s := by linarith
    simp only [z, heq, hbeq, ← pow_two] at hz
    exact lt_irrefl _ hz
  have hbase : partialA l s s ≤ 0 := by
    rw [partialA_square]
    nlinarith
  have hA : StrictAntiOn (fun a => energyAt l (a,s)) (Icc p.1 s) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by
      unfold energyAt familyEnergy Foundation.depthEnergy gaussian; fun_prop)
    intro a ha
    rw [interior_Icc] at ha
    rw [(energy_a_hasDerivAt l a s).deriv]
    exact ((partialA_le_square hl (hp.1.trans ha.1.le) hs.le ha.2.le le_rfl).2 ha.2).trans_le hbase
  have hB : StrictAntiOn (fun b => energyAt l (p.1,b)) (Icc p.2 s) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by
      unfold energyAt familyEnergy Foundation.depthEnergy gaussian; fun_prop)
    intro b hb
    rw [interior_Icc] at hb
    rw [(energy_b_hasDerivAt l p.1 b).deriv]
    exact ((partialA_le_square hl ((hp.1.trans hp.2.1).trans hb.1.le) hp.1
      hb.2.le has.le).2 hb.2).trans_le hbase
  have hfirst := hA ⟨le_rfl, has.le⟩ ⟨has.le, le_rfl⟩ has
  have hsecond := hB.antitoneOn ⟨le_rfl, hbs⟩ ⟨hbs, le_rfl⟩ hbs
  exact sub_pos.mpr (hfirst.trans_le hsecond)

/-- The radial sign in A15 is independent of the chosen diagonal profile. -/
theorem radial_nonneg (hstab : StabilityTheory) {s₀ l₀ : ℝ}
    (hs₀ : stableCritical s₀ l₀) {L : ℝ → ℝ} (hL : softDiagonalProfile L)
    {s : ℝ} (hs : s ∈ Ioc 0 s₀) : 0 ≤ radial s (L s) := by
  obtain ⟨_, K, hK, hK0, hrad⟩ := hstab.2 s₀ l₀ hs₀
  have hsupper : s ≤ (158/1000 : ℝ) := by
    have hb := hs₀.1.2
    norm_num at hb
    linarith [hs.2]
  have hLs := hL.2 s ⟨hs.1, hsupper⟩
  have hKs := hK.2 s ⟨hs.1, hsupper⟩
  have heq : L s = K s := (hKs.2.2.2 (L s) hLs.1).mp hLs.2.1
  rw [heq]
  rcases lt_or_eq_of_le hs.2 with hlt | heq
  · exact (hrad s ⟨hs.1, hlt⟩).le
  · subst s
    rw [hK0, hs₀.2.2.1]

/-- Boundary fencing first preserves the nonpositive half-line. At the
right endpoint, a negative derivative rules out equality by its left slope. -/
theorem forward_negative {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hdiff : ∀ r ∈ Icc a b, DifferentiableAt ℝ f r)
    (hsign : ∀ r ∈ Icc a b, f r ≤ 0 → deriv f r < 0)
    (hstart : f a ≤ 0) : f b < 0 := by
  have hbound : ∀ r ∈ Icc a b, f r ≤ 0 := by
    apply image_le_of_deriv_right_lt_deriv_boundary
      (fun r hr => (hdiff r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hdiff r ⟨hr.1, hr.2.le⟩).hasDerivAt.hasDerivWithinAt)
      hstart (fun r => hasDerivAt_const r (0 : ℝ))
    intro r hr heq
    exact hsign r ⟨hr.1, hr.2.le⟩ heq.le
  have hb : f b ≤ 0 := hbound b ⟨hab.le, le_rfl⟩
  have hdb : deriv f b < 0 := hsign b ⟨hab.le, le_rfl⟩ hb
  by_contra hn
  have hfb : f b = 0 := le_antisymm hb (le_of_not_gt hn)
  classical
  have hcont := (hdiff b ⟨hab.le, le_rfl⟩).hasDerivAt.continuousAt_div
  have hevent : ∀ᶠ r in 𝓝 b,
      (Function.update (fun r => (f r-f b)/(r-b)) b (deriv f b)) r < 0 :=
    hcont.eventually_lt continuousAt_const (by simpa using hdb)
  have hleft : ∀ᶠ r in 𝓝[<] b, a < r ∧ r < b ∧
      (Function.update (fun r => (f r-f b)/(r-b)) b (deriv f b)) r < 0 := by
    filter_upwards [hevent.filter_mono inf_le_left,
      (show ∀ᶠ r in 𝓝 b, a < r from Ioi_mem_nhds hab).filter_mono inf_le_left, self_mem_nhdsWithin] with r hr har hrb
    exact ⟨har, hrb, hr⟩
  obtain ⟨r, har, hrb, hquot⟩ := hleft.exists
  rw [Function.update_of_ne hrb.ne, hfb, sub_zero] at hquot
  exact (not_lt_of_ge (div_nonneg_of_nonpos
    (hbound r ⟨har.le, hrb.le⟩) (sub_nonpos.mpr hrb.le))) hquot

theorem diagonal_gap_differentiable {L : ℝ → ℝ} (hL : softDiagonalProfile L)
    {s : ℝ} (hs : s ∈ Ioo 0 (158/1000 : ℝ)) (p : Param) :
    DifferentiableAt ℝ (fun r => diagonalGap (L r) r p) s := by
  have hLd := hL.1.differentiableAt (isOpen_Ioo.mem_nhds hs)
  unfold diagonalGap energyAt familyEnergy Foundation.depthEnergy gaussian square
  fun_prop

/-- Join the near-diagonal and remaining-region certificates after excluding
the geometrically impossible lower-left branch. -/
theorem nesting_sign (hstab : StabilityTheory) (hnear : n09Spec) (hfar : n10Spec)
    {t m s₀ l₀ : ℝ} {L : ℝ → ℝ}
    (ht : diagonalCritical t m) (hs₀ : stableCritical s₀ l₀)
    (hL : softDiagonalProfile L) {s : ℝ} (hs : s ∈ Icc t s₀)
    {p : Param} (hp : triangle p) (hz : z p < s^2) : NestingSign L s p := by
  have htpos : 0 < t := by have hh := ht.1.1; norm_num at hh; linarith
  have hspos : 0 < s := htpos.trans_le hs.1
  have hsupper : s ≤ (158/1000 : ℝ) := by
    have hh := hs₀.1.2
    norm_num at hh
    linarith [hs.2]
  have hrad := radial_nonneg hstab hs₀ hL ⟨hspos, hs.2⟩
  by_cases hn : NearDiagonal s p
  · exact hnear t m s₀ l₀ L ht hs₀ hL s hs hrad p hp hz hn
  · intro hgap
    have hsb : s < p.2 := by
      by_contra hle
      have hpos := below_square_gap (hL.2 s ⟨hspos, hsupper⟩).1 hspos hrad hp
        (le_of_not_gt hle) hz
      exact (not_lt_of_ge hgap) hpos
    exact hfar t m s₀ l₀ L ht hs₀ hL s hs p hp hsb hz hn hgap

/-- The pointwise strengthened inclusion, including equal-energy competitors. -/
theorem strict_point (hstab : StabilityTheory) (hnear : n09Spec) (hfar : n10Spec)
    {t m s₀ l₀ : ℝ} {L : ℝ → ℝ}
    (ht : diagonalCritical t m) (hs₀ : stableCritical s₀ l₀)
    (hL : softDiagonalProfile L) {x y : ℝ}
    (htx : t ≤ x) (hxy : x < y) (hys : y ≤ s₀)
    {p : Param} (hp : triangle p) (hz : z p < x^2)
    (hgap : diagonalGap (L x) x p ≤ 0) : p ∈ softDeletion L y := by
  have htpos : 0 < t := by have hh := ht.1.1; norm_num at hh; linarith
  have hxpos : 0 < x := htpos.trans_le htx
  have hyupper : y < (158/1000 : ℝ) := by
    have hh := hs₀.1.2
    norm_num at hh
    linarith
  have hprod (r : ℝ) (hr : r ∈ Icc x y) : z p < r^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hr.1) (show 0 ≤ r+x by linarith [hr.1])
    nlinarith
  refine ⟨hp, hprod y ⟨hxy.le, le_rfl⟩, ?_⟩
  apply forward_negative hxy
    (fun r hr => diagonal_gap_differentiable hL ⟨hxpos.trans_le hr.1, hr.2.trans_lt hyupper⟩ p)
    (fun r hr => nesting_sign hstab hnear hfar ht hs₀ hL
      ⟨htx.trans hr.1, hr.2.trans hys⟩ hp (hprod r hr)) hgap

/-- The Gaussian energy is strictly decreasing along the axis up to the
triangular-bipyramid endpoint; the endpoint derivative may vanish. -/
theorem axis_strictAnti {l : ℝ} (hl : 0 < l) :
    StrictAntiOn (fun b => energyAt l (0,b)) (Icc 0 (1/2 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by
    unfold energyAt familyEnergy Foundation.depthEnergy gaussian; fun_prop)
  intro b hb
  rw [interior_Icc] at hb
  rw [(energy_b_hasDerivAt l 0 b).deriv]
  have harg : 2*b^2-1 ≤ -b := by
    have hh := mul_nonneg (show 0 ≤ 1-2*b by linarith [hb.2]) (show 0 ≤ b+1 by linarith [hb.1])
    nlinarith
  have hgauss : gaussian l (2*b^2-1) ≤ gaussian l (-b) := by
    unfold gaussian
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left harg hl.le)
  have hterm : 2*b*gaussian l (2*b^2-1) < gaussian l (-b) := by
    calc
      _ ≤ 2*b*gaussian l (-b) := mul_le_mul_of_nonneg_left hgauss (by linarith [hb.1])
      _ < 1*gaussian l (-b) := mul_lt_mul_of_pos_right (by linarith [hb.2]) (Real.exp_pos _)
      _ = _ := one_mul _
  simp only [partialA, mul_zero, zero_mul, add_zero]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

theorem initial_endpoint_gap {t m : ℝ} (ht : diagonalCritical t m)
    {L : ℝ → ℝ} (hL : softDiagonalProfile L) : diagonalGap (L t) t endpoint = 0 := by
  have htpos : 0 < t := by have hh := ht.1.1; norm_num at hh; linarith
  have htupper : t ≤ (158/1000 : ℝ) := by have hh := ht.1.2; norm_num at hh; linarith
  have hmpos : 0 < m := by have hh := ht.2.1.1; norm_num at hh; linarith
  have heq : m = L t := ((hL.2 t ⟨htpos, htupper⟩).2.2.2 m hmpos).mp ht.2.2.1
  rw [← heq]
  have hg := ht.2.2.2
  unfold gap at hg
  unfold diagonalGap
  linarith

theorem endpoint_gap_nonpos (hstab : StabilityTheory) (hnear : n09Spec) (hfar : n10Spec)
    {t m s₀ l₀ : ℝ} {L : ℝ → ℝ}
    (ht : diagonalCritical t m) (hs₀ : stableCritical s₀ l₀)
    (hL : softDiagonalProfile L) {x : ℝ} (hx : x ∈ Icc t s₀) :
    diagonalGap (L x) x endpoint ≤ 0 := by
  rcases eq_or_lt_of_le hx.1 with heq | hlt
  · subst x
    exact (initial_endpoint_gap ht hL).le
  · have htpos : 0 < t := by have hh := ht.1.1; norm_num at hh; linarith
    have hpoint := strict_point hstab hnear hfar ht hs₀ hL le_rfl hlt hx.2
      (p := endpoint) (by norm_num [triangle, DepthDomain, endpoint])
      (by simpa [z, endpoint] using sq_pos_of_pos htpos) (initial_endpoint_gap ht hL).le
    exact hpoint.2.2.le

/-- An axis zero at the smaller depth enters the larger deletion. Moving it
slightly toward smaller b produces strict opposite signs at the two depths. -/
theorem axis_gap_witness (hstab : StabilityTheory) (hnear : n09Spec) (hfar : n10Spec)
    {t m s₀ l₀ : ℝ} {L : ℝ → ℝ}
    (ht : diagonalCritical t m) (hs₀ : stableCritical s₀ l₀)
    (hL : softDiagonalProfile L) {x y : ℝ}
    (htx : t ≤ x) (hxy : x < y) (hys : y ≤ s₀) :
    ∃ b ∈ Ioo 0 (1/2 : ℝ), 0 < diagonalGap (L x) x (0,b) ∧
      diagonalGap (L y) y (0,b) < 0 := by
  have htpos : 0 < t := by have hh := ht.1.1; norm_num at hh; linarith
  have hxpos : 0 < x := htpos.trans_le htx
  have hxupper : x < (158/1000 : ℝ) := by
    have hh := hs₀.1.2
    norm_num at hh
    linarith
  have hxhalf : x < (1/2 : ℝ) := by linarith
  have hxl : 0 < L x := (hL.2 x ⟨hxpos, hxupper.le⟩).1
  have hrad := radial_nonneg hstab hs₀ hL ⟨hxpos, hxy.le.trans hys⟩
  have hpositive : 0 < diagonalGap (L x) x (0,x) :=
    below_square_gap hxl hxpos hrad ⟨by norm_num, hxpos.le, hxhalf.le⟩ le_rfl
      (by simpa [z] using sq_pos_of_pos hxpos)
  have hend : diagonalGap (L x) x (0,1/2) ≤ 0 :=
    endpoint_gap_nonpos hstab hnear hfar ht hs₀ hL ⟨htx, hxy.le.trans hys⟩
  have hcont : Continuous (fun b : ℝ => diagonalGap (L x) x (0,b)) := by
    unfold diagonalGap energyAt familyEnergy Foundation.depthEnergy gaussian
    fun_prop
  obtain ⟨b, hb, hzero⟩ := intermediate_value_Icc' hxhalf.le hcont.continuousOn ⟨hend, hpositive.le⟩
  have hxb : x < b := by
    apply lt_of_le_of_ne hb.1
    intro heq
    rw [← heq] at hzero
    linarith
  have hbpos : 0 < b := hxpos.trans hxb
  have henter := strict_point hstab hnear hfar ht hs₀ hL htx hxy hys
    (p := (0,b)) ⟨by norm_num, hbpos.le, hb.2⟩
    (by simpa [z] using sq_pos_of_pos hxpos) hzero.le
  have hcontY : Continuous (fun b : ℝ => diagonalGap (L y) y (0,b)) := by
    unfold diagonalGap energyAt familyEnergy Foundation.depthEnergy gaussian
    fun_prop
  have hevent : ∀ᶠ c in 𝓝 b, diagonalGap (L y) y (0,c) < 0 :=
    hcontY.continuousAt.eventually_lt continuousAt_const henter.2.2
  have hleft : ∀ᶠ c in 𝓝[<] b, x < c ∧ c < b ∧ diagonalGap (L y) y (0,c) < 0 := by
    filter_upwards [hevent.filter_mono inf_le_left,
      (show ∀ᶠ c in 𝓝 b, x < c from Ioi_mem_nhds hxb).filter_mono inf_le_left,
      self_mem_nhdsWithin] with c hc hxc hcb
    exact ⟨hxc, hcb, hc⟩
  obtain ⟨c, hxc, hcb, hnegative⟩ := hleft.exists
  have hcpos := hxpos.trans hxc
  have hchalf := hcb.trans_le hb.2
  refine ⟨c, ⟨hcpos, hchalf⟩, ?_, hnegative⟩
  have hstrict := axis_strictAnti hxl ⟨hcpos.le, hchalf.le⟩ ⟨hbpos.le, hb.2⟩ hcb
  unfold diagonalGap at hzero ⊢
  linarith

/-- An open part of the larger deletion on which the smaller gap is positive. -/
def gainPatch (L : ℝ → ℝ) (x y : ℝ) : Set Param :=
  {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1/2 ∧ z p < y^2 ∧
    0 < diagonalGap (L x) x p ∧ diagonalGap (L y) y p < 0}

theorem gainPatch_isOpen (L : ℝ → ℝ) (x y : ℝ) : IsOpen (gainPatch L x y) := by
  change IsOpen ({p : Param | 0 < p.1} ∩
    ({p : Param | p.1 < p.2} ∩ ({p : Param | p.2 < 1/2} ∩
    ({p : Param | p.1*p.2 < y^2} ∩ ({p : Param | 0 < diagonalGap (L x) x p} ∩
      {p : Param | diagonalGap (L y) y p < 0})))))
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter
    ((isOpen_lt (continuous_fst.mul continuous_snd) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_gap (L x) x)).inter
      (isOpen_lt (continuous_gap (L y) y) continuous_const)))))

/-- Move the axis witness into the triangle interior while preserving its
strict signs. The resulting difference contains a nonempty open set. -/
theorem gainPatch_nonempty (hstab : StabilityTheory) (hnear : n09Spec) (hfar : n10Spec)
    {t m s₀ l₀ : ℝ} {L : ℝ → ℝ}
    (ht : diagonalCritical t m) (hs₀ : stableCritical s₀ l₀)
    (hL : softDiagonalProfile L) {x y : ℝ}
    (htx : t ≤ x) (hxy : x < y) (hys : y ≤ s₀) :
    (gainPatch L x y).Nonempty := by
  obtain ⟨b, hb, hpositive, hnegative⟩ :=
    axis_gap_witness hstab hnear hfar ht hs₀ hL htx hxy hys
  have htpos : 0 < t := by have hh := ht.1.1; norm_num at hh; linarith
  have hypos : 0 < y := (htpos.trans_le htx).trans hxy
  have hcontX : Continuous (fun a : ℝ => diagonalGap (L x) x (a,b)) := by
    unfold diagonalGap energyAt familyEnergy Foundation.depthEnergy gaussian
    fun_prop
  have hcontY : Continuous (fun a : ℝ => diagonalGap (L y) y (a,b)) := by
    unfold diagonalGap energyAt familyEnergy Foundation.depthEnergy gaussian
    fun_prop
  have hX : ∀ᶠ a in 𝓝 0, 0 < diagonalGap (L x) x (a,b) :=
    continuousAt_const.eventually_lt hcontX.continuousAt hpositive
  have hY : ∀ᶠ a in 𝓝 0, diagonalGap (L y) y (a,b) < 0 :=
    hcontY.continuousAt.eventually_lt continuousAt_const hnegative
  have hprod : ∀ᶠ a in 𝓝 (0 : ℝ), a*b < y^2 :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
      (by simpa using sq_pos_of_pos hypos)
  have hright : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a < b ∧ a*b < y^2 ∧
      0 < diagonalGap (L x) x (a,b) ∧ diagonalGap (L y) y (a,b) < 0 := by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ a in 𝓝 (0 : ℝ), a < b from Iio_mem_nhds hb.1).filter_mono inf_le_left,
      hprod.filter_mono inf_le_left, hX.filter_mono inf_le_left,
      hY.filter_mono inf_le_left] with a ha hab hprod hX hY
    exact ⟨ha, hab, hprod, hX, hY⟩
  obtain ⟨a, ha, hab, hprod, hX, hY⟩ := hright.exists
  exact ⟨(a,b), ha, hab, hb.2, hprod, hX, hY⟩

theorem compact_domain : IsCompact domain := by
  have hc : IsClosed domain :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  apply (isCompact_Icc : IsCompact (Icc ((0 : ℝ), (0 : ℝ)) (1/2,1/2))).of_isClosed_subset hc
  intro p hp
  rcases hp with ⟨ha, hab, hb⟩
  exact ⟨⟨ha, ha.trans hab⟩, ⟨hab.trans hb, hb⟩⟩

/-- Strict volume growth follows from the disjoint positive-volume open patch,
not merely from strict set inclusion. -/
theorem strict_volume (hstab : StabilityTheory) (hnear : n09Spec) (hfar : n10Spec)
    {t m s₀ l₀ : ℝ} {L : ℝ → ℝ}
    (ht : diagonalCritical t m) (hs₀ : stableCritical s₀ l₀)
    (hL : softDiagonalProfile L) {x y : ℝ}
    (htx : t ≤ x) (hxy : x < y) (hys : y ≤ s₀) :
    volume (softDeletion L x) < volume (softDeletion L y) := by
  have hsubset : softDeletion L x ⊆ softDeletion L y := by
    intro p hp
    exact strict_point hstab hnear hfar ht hs₀ hL htx hxy hys hp.1 hp.2.1 hp.2.2.le
  have hpatch : gainPatch L x y ⊆ softDeletion L y := by
    intro p hp
    exact ⟨⟨hp.1.le, hp.2.1.le, hp.2.2.1.le⟩, hp.2.2.2.1, hp.2.2.2.2.2⟩
  have hdisjoint : Disjoint (softDeletion L x) (gainPatch L x y) := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_ge hp.2.2.le) hq.2.2.2.2.1
  have hdomain : softDeletion L x ⊆ domain := fun p hp => hp.1
  have hfinite : volume (softDeletion L x) ≠ ∞ :=
    (measure_lt_top_of_subset hdomain compact_domain.measure_ne_top).ne
  have hpos : 0 < volume (gainPatch L x y) :=
    (gainPatch_isOpen L x y).measure_pos volume
      (gainPatch_nonempty hstab hnear hfar ht hs₀ hL htx hxy hys)
  calc
    volume (softDeletion L x) < volume (softDeletion L x) + volume (gainPatch L x y) :=
      ENNReal.lt_add_right hfinite hpos.ne'
    _ = volume (softDeletion L x ∪ gainPatch L x y) :=
      (measure_union hdisjoint (gainPatch_isOpen L x y).measurableSet).symm
    _ ≤ volume (softDeletion L y) := measure_mono (union_subset hsubset hpatch)

end A16

/-- PD-A16: strengthened pointwise nesting and strict area growth of the soft
Gaussian deletion regions. -/
theorem a16 : a16Spec := by
  intro _hAxis hstab hnear hfar t m s₀ l₀ L ht hs₀ hL x y htx hxy hys
  constructor
  · intro p hp hz hg
    exact A16.strict_point hstab hnear hfar ht hs₀ hL htx hxy hys hp hz hg
  · exact A16.strict_volume hstab hnear hfar ht hs₀ hL htx hxy hys

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain

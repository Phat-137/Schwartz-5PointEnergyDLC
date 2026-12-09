import FivePointMonotone.Solutions.PhaseDiagram.Domain.A06
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-! # Necessary deletions for the two retained depth intervals

The A18 spectrum gives a comparison with the normalized kernel at every
retained point of smaller product. The F5 and F9 supports put equal-energy
points on the opposite side, so A20 excludes the strict sublevel sets.

For F7 we use GaussianShape in place of a local Hessian calculation.
Near a strictly stable square, positivity of k at the square root of the
product persists, giving a square minimizer on every nearby fiber.
The product cutoff is imposed before taking the closure of the off-diagonal
realizations. This lets continuous induction reach the final depth itself.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain

open FivePointMonotone.PhaseDiagram.Domain Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
namespace A21

variable {a b c s t l v x y u : ℝ} {p : Param} {L : ℝ → ℝ} {Ω : Set Param} {ρ : Measure ℝ}

/-! The normalized kernel at zero and the two strict comparisons used by F0. -/

private def phi (l x : ℝ) := x * dslope Real.exp 0 (l * x)
private def E (l : ℝ) : Param → ℝ := familyEnergy (phi l)

private lemma E_cont : Continuous (fun q : ℝ × Param => E q.1 q.2) := by
  have hc : Continuous (dslope Real.exp 0) := by
    rw [← continuousOn_univ, continuousOn_dslope univ_mem]
    exact ⟨Real.continuous_exp.continuousOn, Real.differentiable_exp 0⟩
  simp only [E, familyEnergy, Foundation.depthEnergy, phi]
  fun_prop

private lemma phi_zero (x : ℝ) : phi 0 x = x := by simp [phi, Real.deriv_exp]

private lemma phi_mul (l x : ℝ) : l * phi l x = gaussian l x - 1 := by
  have h := sub_smul_dslope Real.exp 0 (l*x)
  rw [sub_zero, smul_eq_mul, Real.exp_zero] at h
  exact (mul_assoc l x _).symm.trans h

private lemma E_mul (l : ℝ) (p : Param) : l * E l p = energyAt l p - 10 := by
  simp only [E, energyAt, familyEnergy, Foundation.depthEnergy]
  linear_combination 2 * phi_mul l (-p.1) + 2 * phi_mul l (-p.2) +
    4 * phi_mul l (p.1*p.2) + phi_mul l (2*p.1^2 - 1) + phi_mul l (2*p.2^2 - 1)

private lemma energy_deriv_zero (p : Param) :
    HasDerivAt (fun l => energyAt l p) (E 0 p) 0 := by
  have hd (x : ℝ) : HasDerivAt (fun l => gaussian l x) (phi 0 x) 0 := by
    simpa [phi_zero, gaussian] using ((hasDerivAt_id' (0 : ℝ)).mul_const x).exp
  exact (((((hd (-p.1)).const_mul 2).add ((hd (-p.2)).const_mul 2)).add
    ((hd (p.1*p.2)).const_mul 4)).add (hd (2*p.1^2-1))).add (hd (2*p.2^2-1))

private lemma diff_eq (s : ℝ) (p : Param) (l : ℝ) :
    normalizedDifference s p l = E l (square s) - E l p := by
  unfold normalizedDifference
  split
  · simp only [diagonalGap, neg_sub, *]
    exact ((energy_deriv_zero _).sub (energy_deriv_zero _)).deriv
  · rename_i hl
    rw [div_eq_iff hl, diagonalGap]
    linear_combination E_mul l p - E_mul l (square s)

private lemma diff_cont (s : ℝ) (p : Param) : Continuous (normalizedDifference s p) := by
  simp_rw [show normalizedDifference s p = fun l => E l (square s) - E l p from
    funext (diff_eq s p)]
  have aux (q : Param) : Continuous (fun l => E l q) :=
    E_cont.comp (f := fun l : ℝ => (l,q)) (by fun_prop)
  exact (aux _).sub (aux _)

private lemma gauss_pos (l x : ℝ) : 0 < gaussian l x := Real.exp_pos _

private lemma gauss_mono (hl : 0 ≤ l) (h : x ≤ y) : gaussian l x ≤ gaussian l y :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hl)

private lemma phi_tangent (hl : 0 ≤ l) (x y : ℝ) :
    gaussian l x * (y-x) ≤ phi l y - phi l x := by
  rcases hl.eq_or_lt with h | h
  · subst l
    simp [phi_zero, gaussian]
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (l*(y-x))) (gauss_pos l x).le
  have he : gaussian l x * Real.exp (l*(y-x)) = gaussian l y := by
    unfold gaussian
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at ht
  apply (mul_le_mul_iff_right₀ h).mp
  rw [mul_sub l, phi_mul, phi_mul]
  linarith

private def slopeA (l a b : ℝ) :=
  -2 * gaussian l (-a) + 4 * b * gaussian l (a*b) + 4 * a * gaussian l (2*a^2-1)

private lemma energy_tangent (hl : 0 ≤ l) (a b x y : ℝ) :
    slopeA l a b * (x-a) + slopeA l b a * (y-b) +
      4 * gaussian l (a*b) * (x-a) * (y-b) +
      2 * gaussian l (2*a^2-1) * (x-a)^2 + 2 * gaussian l (2*b^2-1) * (y-b)^2
    ≤ E l (x,y) - E l (a,b) := by
  simp only [E, familyEnergy, Foundation.depthEnergy, slopeA, mul_comm b a]
  linear_combination 2 * phi_tangent hl (-a) (-x) + 2 * phi_tangent hl (-b) (-y) +
    4 * phi_tangent hl (a*b) (x*y) + phi_tangent hl (2*a^2-1) (2*x^2-1) +
    phi_tangent hl (2*b^2-1) (2*y^2-1)

private lemma coord_tangent (hl : 0 ≤ l) (b : ℝ) (hne : x ≠ a) :
    slopeA l a b * (x-a) < E l (x,b) - E l (a,b) := by
  have h := energy_tangent hl a b x b
  have hs := mul_pos (show 0 < 2 * gaussian l (2*a^2-1) by exact mul_pos two_pos (gauss_pos _ _))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith

private lemma coord_convex (hl : 0 ≤ l) (b : ℝ) (S : Set ℝ) (hc : Convex ℝ S) :
    StrictConvexOn ℝ S (fun a => E l (a,b)) := by
  refine ⟨hc, ?_⟩
  intro x _ y _ hxy u v hu hv huv
  simp only [smul_eq_mul]
  let c := u*x + v*y
  have hx : x ≠ c := by
    have hh : x - c = v * (x-y) := by dsimp [c]; linear_combination -x * huv
    exact sub_ne_zero.mp (hh ▸ mul_ne_zero hv.ne' (sub_ne_zero.mpr hxy))
  have hy : y ≠ c := by
    have hh : y - c = u * (y-x) := by dsimp [c]; linear_combination -y * huv
    exact sub_ne_zero.mp (hh ▸ mul_ne_zero hu.ne' (sub_ne_zero.mpr hxy.symm))
  have h := add_lt_add (mul_lt_mul_of_pos_left (coord_tangent hl b hx) hu)
    (mul_lt_mul_of_pos_left (coord_tangent hl b hy) hv)
  have hz : u * (x-c) + v * (y-c) = 0 := by
    rw [mul_sub, mul_sub, sub_add_sub_comm, ← add_mul, huv, one_mul]
    exact sub_self _
  change E l (c,b) < _
  linear_combination h + (-slopeA l c b) * hz - E l (c,b) * huv

private lemma axis_anti (hl : 0 ≤ l) : StrictAntiOn (fun b => E l (0,b)) (Icc 0 (1/2)) := by
  intro x _ y hy hxy
  have hge := gauss_pos l (-y)
  have hs : slopeA l y 0 ≤ 0 := by
    have h := gauss_mono hl (show 2*y^2-1 ≤ -y by nlinarith [hy.1, hy.2])
    unfold slopeA
    nlinarith [mul_le_mul_of_nonneg_left h hy.1, hy.2]
  have hp := mul_nonneg_of_nonpos_of_nonpos hs (sub_nonpos.mpr hxy.le)
  have he := energy_tangent hl 0 y 0 x
  have hq := mul_pos (mul_pos two_pos (gauss_pos l (2*y^2-1)))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy.ne))
  linarith

private lemma square_lower (hl : 0 < l) (hr : 0 ≤ radial s l)
    (hx : x < s) (hy : y ≤ s) : 0 < diagonalGap l s (x,y) := by
  have h := energy_tangent hl.le s s x y
  have hs : slopeA l s s = -2 * radial s l := by
    unfold slopeA radial
    rw [← sq s]
    ring
  rw [hs] at h
  have h₁ := mul_nonneg_of_nonpos_of_nonpos (show -2 * radial s l ≤ 0 by linarith)
    (sub_nonpos.mpr hx.le)
  have h₂ := mul_nonneg_of_nonpos_of_nonpos (show -2 * radial s l ≤ 0 by linarith)
    (sub_nonpos.mpr hy)
  have h₃ := mul_nonneg (mul_pos (show (0:ℝ) < 4 by norm_num) (gauss_pos l (s*s))).le
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.le) (sub_nonpos.mpr hy))
  have h₄ := mul_pos (mul_pos two_pos (gauss_pos l (2*s^2-1)))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne))
  have h₅ := mul_nonneg (mul_pos two_pos (gauss_pos l (2*s^2-1))).le (sq_nonneg (y-s))
  have hd : 0 < E l (x,y) - E l (s,s) := by linarith
  have hh := mul_pos hl hd
  rw [mul_sub, E_mul, E_mul] at hh
  unfold diagonalGap square
  linarith

private lemma diagonal_min (hl : 0 < l) (hr : radial s l = 0) (hne : x ≠ s) :
    0 < diagonalGap l s (square x) := by
  have h := energy_tangent hl.le s s x x
  have hs : slopeA l s s = -2 * radial s l := by
    unfold slopeA radial
    rw [← sq s]
    ring
  rw [hs, hr] at h
  have h₁ := mul_pos (mul_pos (show (0:ℝ) < 4 by norm_num) (gauss_pos l (s*s)))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have h₂ := mul_nonneg (mul_pos two_pos (gauss_pos l (2*s^2-1))).le (sq_nonneg (x-s))
  have hd : 0 < E l (x,x) - E l (s,s) := by linarith
  have hh := mul_pos hl hd
  rw [mul_sub, E_mul, E_mul] at hh
  unfold diagonalGap square
  linarith

/-! Uniform bounds and integration of the comparisons for an A18 limit spectrum. -/

private lemma phi_bound (hl : 0 ≤ l) (hs : s ≤ 1/2) (hs' : 0 ≤ s) (hx : x ∈ Icc (-1) (s^2)) :
    |phi l x| ≤ gaussian l (s^2) := by
  have hlo := phi_tangent hl 0 x
  have hhi := phi_tangent hl x 0
  have h0 : phi l 0 = 0 := by simp [phi]
  have hg : gaussian l 0 = 1 := by simp [gaussian]
  rw [h0, hg] at hlo
  rw [h0] at hhi
  have h₁ := gauss_mono hl (sq_nonneg s)
  rw [hg] at h₁
  have hx1 : x ≤ 1 := by nlinarith [hx.2]
  rw [abs_le]
  constructor
  · linarith [hx.1]
  · linarith [mul_le_of_le_one_right (gauss_pos l x).le hx1, gauss_mono hl hx.2]

private lemma E_bound (hl : 0 ≤ l) (hs : s ∈ Ioo 0 (1/2)) (hp : p ∈ constrained domain (s^2)) :
    ‖E l p‖ ≤ 10 * gaussian l (s^2) := by
  obtain ⟨⟨ha,hab,hb⟩,hz⟩ := hp
  change p.1*p.2 ≤ s^2 at hz
  have h₁ := abs_le.mp (phi_bound hl hs.2.le hs.1.le
    (show -p.1 ∈ Icc (-1) (s^2) from ⟨by linarith, by nlinarith⟩))
  have h₂ := abs_le.mp (phi_bound hl hs.2.le hs.1.le
    (show -p.2 ∈ Icc (-1) (s^2) from ⟨by linarith, by nlinarith⟩))
  have h₃ := abs_le.mp (phi_bound hl hs.2.le hs.1.le
    (show p.1*p.2 ∈ Icc (-1) (s^2) from ⟨by nlinarith,hz⟩))
  have h₄ := abs_le.mp (phi_bound hl hs.2.le hs.1.le
    (show 2*p.1^2-1 ∈ Icc (-1) (s^2) from ⟨by nlinarith,by nlinarith⟩))
  have h₅ := abs_le.mp (phi_bound hl hs.2.le hs.1.le
    (show 2*p.2^2-1 ∈ Icc (-1) (s^2) from ⟨by nlinarith,by nlinarith⟩))
  rw [Real.norm_eq_abs, abs_le]
  simp only [E, familyEnergy, Foundation.depthEnergy]
  constructor <;> linarith

private lemma E_meas (p : Param) : AEStronglyMeasurable (fun l => E l p) ρ :=
  (E_cont.comp (f := fun l : ℝ => (l,p)) (by fun_prop)).aestronglyMeasurable

private def G (ρ : Measure ℝ) (p : Param) := ∫ l, E l p ∂ρ

private structure Limit (ρ : Measure ℝ) (s : ℝ) : Prop where
  depth : s ∈ Ioo 0 (1/2)
  nonneg : ∀ᵐ l ∂ρ, 0 ≤ l
  moment : Integrable (fun l => gaussian l (s^2)) ρ
  rad : 0 ≤ ∫ l, radial s l ∂ρ
  split : (∫ l, k l s ∂ρ) ≤ 0

namespace Limit
variable (H : Limit ρ s)
include H

private lemma cont : ContinuousOn (G ρ) (constrained domain (s^2)) := by
  apply continuousOn_of_dominated (F := fun p l => E l p) (fun p _ => E_meas p) _
    (H.moment.const_mul 10)
  · exact Eventually.of_forall fun l =>
      (E_cont.comp (f := fun p => (l,p)) (by fun_prop)).continuousOn
  · exact fun p hp => H.nonneg.mono fun l hl => E_bound hl H.depth hp

private lemma energy_int (hp : p ∈ constrained domain (s^2)) : Integrable (fun l => E l p) ρ :=
  (H.moment.const_mul 10).mono' (E_meas p) (H.nonneg.mono fun _ hl => E_bound hl H.depth hp)

private lemma diff_int (hp : triangle p) (hz : z p ≤ s^2) :
    Integrable (normalizedDifference s p) ρ ∧
    (∫ l, normalizedDifference s p l ∂ρ) = G ρ (square s) - G ρ p := by
  have h₁ := H.energy_int (p := square s)
    ⟨⟨H.depth.1.le,le_rfl,H.depth.2.le⟩, show s*s ≤ s^2 by rw [sq]⟩
  have h₂ := H.energy_int (p := p) ⟨hp,hz⟩
  rw [show normalizedDifference s p = fun l => E l (square s) - E l p from funext (diff_eq s p)]
  exact ⟨h₁.sub h₂, integral_sub h₁ h₂⟩

private lemma gauss_int (hx : x ≤ s^2) : Integrable (fun l => gaussian l x) ρ := by
  apply H.moment.mono' (Continuous.aestronglyMeasurable (by unfold gaussian; fun_prop))
  filter_upwards [H.nonneg] with l hl
  rw [Real.norm_eq_abs, abs_of_pos (gauss_pos _ _)]
  exact gauss_mono hl hx

private lemma weight_int (hx : x < s^2) : Integrable (fun l => l * gaussian l x) ρ := by
  have h := sub_pos.mpr hx
  apply (H.moment.div_const (s^2-x)).mono'
    (Continuous.aestronglyMeasurable (by unfold gaussian; fun_prop))
  filter_upwards [H.nonneg] with l hl
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl (gauss_pos l x).le), le_div_iff₀ h]
  have he : gaussian l x * Real.exp (l*(s^2-x)) = gaussian l (s^2) := by
    unfold gaussian
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← he]
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (l*(s^2-x))) (gauss_pos l x).le
  linarith [gauss_pos l x]

private lemma rad_int : Integrable (radial s) ρ := by
  have hs := H.depth
  exact (H.gauss_int (x := -s) (by nlinarith [hs.1])).sub
    (((H.gauss_int le_rfl).add (H.gauss_int (x := 2*s^2-1) (by nlinarith [hs.1,hs.2]))).const_mul (2*s))

private lemma k_int : Integrable (fun l => k l s) ρ := by
  have hs := H.depth
  have h₁ : -s < s^2 := by nlinarith [hs.1]
  have h₂ : 2*s^2-1 < s^2 := by nlinarith [hs.1,hs.2]
  have ha := ((H.weight_int h₁).const_mul s).sub (H.gauss_int h₁.le)
  have hb := ((H.gauss_int h₂.le).add ((H.weight_int h₂).const_mul (2*s^2))).const_mul (4*s)
  refine (ha.add hb).congr (Eventually.of_forall fun l => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, k]
  ring

omit H in
private lemma integral_strict [IsProbabilityMeasure ρ] {f g : ℝ → ℝ}
    (hf : Integrable f ρ) (hg : Integrable g ρ) (h : ∀ᵐ l ∂ρ, f l < g l) :
    (∫ l, f l ∂ρ) < ∫ l, g l ∂ρ := by
  have hle : 0 ≤ᵐ[ρ] g - f := h.mono fun _ h' => sub_nonneg.mpr h'.le
  have hpos := integral_nonneg_of_ae hle
  have hne : (∫ l, (g-f) l ∂ρ) ≠ 0 := by
    intro he
    have he' := (integral_eq_zero_iff_of_nonneg_ae hle (hg.sub hf)).mp he
    obtain ⟨l,hl,hl'⟩ := (h.and he').exists
    exact (sub_pos.mpr hl).ne' hl'
  simp only [Pi.sub_apply, integral_sub hg hf] at hpos hne
  exact sub_pos.mp (lt_of_le_of_ne hpos hne.symm)

private lemma convex [IsProbabilityMeasure ρ] (hb : b ∈ Ioc s (1/2)) :
    StrictConvexOn ℝ (Icc 0 (s^2/b)) (fun a => G ρ (a,b)) := by
  have hb0 := H.depth.1.trans hb.1
  have hi (a : ℝ) (ha : a ∈ Icc 0 (s^2/b)) : Integrable (fun l => E l (a,b)) ρ := by
    have h := (le_div_iff₀ hb0).mp ha.2
    have hab : a ≤ b := by nlinarith [hb.1,H.depth.1]
    exact H.energy_int (p := (a,b)) ⟨⟨ha.1,hab,hb.2⟩,h⟩
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy u v hu hv huv
  have hc := (convex_Icc _ _ : Convex ℝ (Icc 0 (s^2/b))) hx hy hu.le hv.le huv
  have hx' := (hi x hx).const_mul u
  have hy' := (hi y hy).const_mul v
  have h := integral_strict (hi _ hc) (hx'.add hy') (H.nonneg.mono fun l hl =>
    (coord_convex hl b _ (convex_Icc 0 (s^2/b))).2 hx hy hxy hu hv huv)
  simp only [Pi.add_apply, integral_add hx' hy', integral_const_mul, smul_eq_mul] at h
  exact h

private lemma anti [IsProbabilityMeasure ρ] : StrictAntiOn (fun b => G ρ (0,b)) (Icc 0 (1/2)) := by
  have hi (b : ℝ) (hb : b ∈ Icc 0 (1/2)) : Integrable (fun l => E l (0,b)) ρ :=
    H.energy_int (p := (0,b)) ⟨⟨le_rfl,hb.1,hb.2⟩, show 0*b ≤ s^2 by nlinarith⟩
  intro x hx y hy hxy
  exact integral_strict (hi y hy) (hi x hx) (H.nonneg.mono fun _ hl => axis_anti hl hx hy hxy)

end Limit

/-! At a nonnegative value of k, the unique peak lies to the left.
The fixed-product part of GaussianShape is then enough both at the
given depth and on a full neighborhood of a strictly stable square. -/

private lemma z_range (hp : triangle p) : z p ∈ Icc 0 (1/4) := by
  obtain ⟨ha,hab,hb⟩ := hp
  unfold z
  exact ⟨mul_nonneg ha (ha.trans hab), by nlinarith⟩

private lemma fiber_square (shape : GaussianShape) (hl : 0 < l) (hs : s ∈ Ioo 0 (1/2))
    (hk : 0 ≤ k l s) (hu : u ∈ Icc (s^2) (1/4)) :
    uniqueMinOn (gaussian l) (fiber u) (square (Real.sqrt u)) := by
  obtain ⟨c,_,_,_,_,hzero,_,hf,_⟩ := shape l hl
  have hc : Continuous (k l) := by unfold k gaussian; fun_prop
  have h0 : k l 0 < 0 := by norm_num [k,gaussian]
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hs.1.le hc.continuousOn
    (show 0 ∈ Icc _ _ from ⟨h0.le,hk⟩)
  have hr0 : 0 < r := hr.1.lt_of_ne (by intro h; subst r; exact h0.ne he)
  have hr' := (hzero r ⟨hr0,hr.2.trans_lt hs.2⟩).mp he
  subst c
  exact hf u ⟨(pow_le_pow_left₀ hr0.le hr.2 2).trans hu.1, hu.2⟩

private lemma fiber_compare (hp : triangle p) (hz : z p = u)
    (hmin : uniqueMinOn (gaussian l) (fiber u) (square s)) :
    energyAt l (square s) ≤ energyAt l p ∧
      (energyAt l p ≤ energyAt l (square s) → p = square s) := by
  have hm := (hmin _).mpr rfl
  exact ⟨hm.2 _ ⟨hp,hz⟩, fun h => (hmin _).mp ⟨⟨hp,hz⟩, fun q hq => h.trans (hm.2 q hq)⟩⟩

private lemma high_gap (shape : GaussianShape) (hl : 0 < l) (ht : t ∈ Ioo 0 (1/2))
    (hk : 0 ≤ k l t) (hr : radial s l = 0) (hp : triangle p) (hz : t^2 ≤ z p)
    (hne : p ≠ square s) : 0 < diagonalGap l s p := by
  have hm := fiber_square shape hl ht hk ⟨hz,(z_range hp).2⟩
  obtain ⟨hlo,he⟩ := fiber_compare hp rfl hm
  unfold diagonalGap
  apply sub_pos.mpr
  rcases eq_or_ne (Real.sqrt (z p)) s with h | h
  · rw [h] at he hlo
    exact lt_of_not_ge fun hh => hne (he hh)
  · exact (sub_pos.mp (diagonal_min hl hr h)).trans_le hlo

private lemma right_gap (shape : GaussianShape) (hl : 0 < l) (hs : s ∈ Ioo 0 (1/2))
    (hk : 0 ≤ k l s) (hb : b ∈ Ioc s (1/2)) : 0 < diagonalGap l s (s^2/b,b) := by
  have hb0 := hs.1.trans hb.1
  have hp : triangle (s^2/b,b) :=
    ⟨div_nonneg (sq_nonneg s) hb0.le, (div_le_iff₀ hb0).mpr (by nlinarith [hs.1,hb.1]), hb.2⟩
  have hz : z (s^2/b,b) = s^2 := div_mul_cancel₀ _ hb0.ne'
  have hm := fiber_square shape hl hs hk (u := s^2) ⟨le_rfl,by nlinarith [hs.1,hs.2]⟩
  rw [Real.sqrt_sq hs.1.le] at hm
  exact sub_pos.mpr (lt_of_not_ge fun hh =>
    hb.1.ne' (congrArg Prod.snd ((fiber_compare hp hz hm).2 hh)))

private lemma straddle (hs : 0 < s) (hl : 0 < l) (hr : 0 ≤ radial s l)
    (hp : triangle p) (hz : z p < s^2) (he : diagonalGap l s p ≤ 0) :
    p.1 < s ∧ s < p.2 := by
  have ha : p.1 < s := by
    by_contra! h
    rw [sq] at hz
    exact hz.not_ge ((mul_self_le_mul_self hs.le h).trans (mul_le_mul_of_nonneg_left hp.2.1 hp.1))
  exact ⟨ha,lt_of_not_ge fun hb => he.not_gt (square_lower hl hr ha hb)⟩

private lemma compact_domain : IsCompact domain := by
  have closed : IsClosed domain :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1/2)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1/2))).of_isClosed_subset closed ?_
  rintro p ⟨ha, hab, hb⟩
  exact ⟨⟨ha, hab.trans hb⟩, ha.trans hab, hb⟩

private lemma square_cont : Continuous square := by unfold square; fun_prop

private lemma pull_single (l : ℝ) : pullbackPotential (distanceGaussian l) = gaussian l := by
  ext x
  unfold pullbackPotential distanceGaussian
  rw [show 1 - (2 - 2*x)/2 = x by ring]

private lemma single_positive (hl : 0 < l) : Foundation.PositiveHalfline (distanceGaussian l) := by
  have hd (x : ℝ) : HasDerivAt (distanceGaussian l) ((-l/2) * distanceGaussian l x) x := by
    unfold distanceGaussian gaussian
    convert ((((hasDerivAt_id' x).div_const 2).const_sub 1).const_mul l).exp using 1
    ring
  have hi (n : ℕ) : deriv^[n] (distanceGaussian l) =
      fun x => (-l/2)^n * distanceGaussian l x := by
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      ext x
      refine Eq.trans ((hd x).const_mul ((-l/2)^n)).deriv ?_
      ring
  refine ⟨ContDiff.contDiffOn ?_, ?_, 2, 1, by norm_num, by norm_num, ?_⟩
  · unfold distanceGaussian gaussian
    fun_prop
  · intro n x _
    rw [hi, ← mul_assoc, ← mul_pow, show -1 * (-l/2) = l/2 by ring]
    exact mul_nonneg (pow_nonneg (by positivity) n) (gauss_pos _ _).le
  · exact (Real.exp_lt_exp.mpr (show l * (1-2/2) < l * (1-1/2) by linarith)).ne

/-- The product cut belongs inside the closure. This also allows the upper
endpoint to be reached by closedness alone. -/
private def accessible (Ω : Set Param) (b : ℝ) :=
  closure {p | p ∈ restrictedRealizable Ω ∧ p.1 < p.2 ∧ z p ≤ b^2}

private lemma accessible_of_min (hΩ : retainedClass Ω b) (ht : t ∈ Ioo 0 b)
    (hl : 0 < l) (hm : isMinOn (gaussian l) Ω (square t)) : square t ∈ accessible Ω b := by
  have hc : square t ∈ offDiagonalClosure Ω :=
    hΩ.2.2.2 ⟨⟨distanceGaussian l, single_positive hl, by rw [pull_single]; exact hm⟩,t,rfl⟩
  have hz : ∀ᶠ p in 𝓝 (square t), z p < b^2 := by
    have h : Continuous z := by unfold z; fun_prop
    exact h.continuousAt.eventually (gt_mem_nhds (show t*t < b^2 by nlinarith [ht.1,ht.2]))
  apply mem_closure_iff_frequently.mpr
  exact ((mem_closure_iff_frequently.mp hc).and_eventually hz).mono
    fun p h => ⟨h.1.1,h.1.2,h.2.le⟩

private lemma accessible_start (phase : GaussianFamilyPhase s l) (hs : 0 < s)
    (hsb : s ≤ b) (hΩ : retainedClass Ω b) (hl : 0 < l) : square s ∈ accessible Ω b := by
  have hc : IsClosed (square ⁻¹' accessible Ω b) :=
    (show IsClosed (accessible Ω b) from isClosed_closure).preimage square_cont
  have hsub : Ioo 0 s ⊆ square ⁻¹' accessible Ω b := by
    intro x hx
    obtain ⟨q,hq,hm⟩ := phase.2.2.2 x hx
    have hm' := (hm _).mpr rfl
    have hx' : x ∈ Ioo 0 b := ⟨hx.1,hx.2.trans_le hsb⟩
    exact accessible_of_min hΩ hx' (hl.trans hq)
      ⟨hΩ.2.2.1 ⟨x,⟨hx'.1.le,hx'.2.le⟩,rfl⟩,fun p hp => hm'.2 p (hΩ.2.1 hp)⟩
  exact closure_minimal hsub hc (show s ∈ closure (Ioo 0 s) by
    rw [closure_Ioo hs.ne]; exact ⟨hs.le,le_rfl⟩)

/-! F9. The negative block is now 5 through 9. The series expansion comes
from A06 and the tail estimate begins at the N11 cutoff. -/

/-- A change of sign can cross only one of the two ends of the negative block. -/
private lemma two_changes (a : ℕ → ℝ) (r : ℕ) (h0 : a 0 = 0)
    (ha : ∀ n : ℕ, 1 ≤ n → if 5 ≤ n ∧ n ≤ r then a n < 0 else 0 < a n) :
    ¬ MoreThanSignChanges a 2 := by
  have neg : ∀ i, a i < 0 → 5 ≤ i ∧ i ≤ r := by
    intro i hi
    have hi0 : i ≠ 0 := by rintro rfl; exact hi.ne h0
    by_contra h
    specialize ha i (by omega)
    rw [ite_eq_right h] at ha
    exact ha.asymm hi
  have pos : ∀ i, 0 < a i → ¬ (5 ≤ i ∧ i ≤ r) := by
    intro i hi h
    specialize ha i (by omega)
    rw [ite_eq_left h] at ha
    exact ha.asymm hi
  have cross : ∀ i j, i < j → a i * a j < 0 →
      (i < 5 ∧ 5 ≤ j) ∨ (i ≤ r ∧ r < j) := by
    intro i j hij h
    rcases mul_neg_iff.mp h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · specialize pos i hi
      specialize neg j hj
      omega
    · specialize neg i hi
      specialize pos j hj
      omega
  rintro ⟨f, hf, h⟩
  have h₁ := cross (f 0) (f 1) (hf (by decide)) (h 0)
  have h₂ := cross (f 1) (f 2) (hf (by decide)) (h 1)
  have h₃ := cross (f 2) (f 3) (hf (by decide)) (h 2)
  omega

/-- A nonzero calibrated quotient ensures that both derivatives exist,
and makes the value and the derivative of the shifted support vanish. -/
private lemma calibrated_root (f g : ℝ → ℝ) (l c : ℝ)
    (hf : f l = 0) (hg : g l = 0) (hc : c ≠ 0)
    (hc' : c = -deriv f l / (l * deriv g l)) :
    let F := fun x => Real.exp x * (f x + c * x * g x)
    F l = 0 ∧ deriv F l = 0 := by
  have den : l * deriv g l ≠ 0 := by
    intro h
    exact hc (by rw [hc', h, div_zero])
  have df : deriv f l ≠ 0 := by
    intro h
    exact hc (by rw [hc', h, neg_zero, zero_div])
  have dg := right_ne_zero_of_mul den
  have hdf := (differentiableAt_of_deriv_ne_zero df).hasDerivAt
  have hdg := (differentiableAt_of_deriv_ne_zero dg).hasDerivAt
  have he := (Real.hasDerivAt_exp l).mul (hdf.add (((hasDerivAt_id' l).const_mul c).mul hdg))
  refine ⟨by simp [hf, hg], (he.congr_deriv ?_).deriv⟩
  simp only [Pi.add_apply, Pi.mul_apply, hf, hg, mul_zero, zero_add, add_zero]
  rw [mul_assoc c l, (eq_div_iff den).mp hc', add_neg_cancel, mul_zero]

/-- Apply the power-series criterion after dividing the signed coefficients
by the positive factorial, then remove the positive exponential factor. -/
private lemma support_of_signs (hpow : PowerSeriesSupport) (F : ℝ → ℝ)
    (c : ℕ → ℝ) (r : ℕ) (l : ℝ) (hl : 0 < l)
    (hsum : ∀ t, HasSum (fun n : ℕ => if n = 0 then 0 else c n * t^n / n.factorial)
      (Real.exp t * F t))
    (hsign : ∀ n : ℕ, 1 ≤ n → if 5 ≤ n ∧ n ≤ r then c n < 0 else 0 < c n)
    (hroot : Real.exp l * F l = 0 ∧ deriv (fun t => Real.exp t * F t) l = 0) :
    OnlyPositiveDoubleRootSupport F l := by
  let a := fun n : ℕ => if n = 0 then 0 else c n / (n.factorial : ℝ)
  have h0 : a 0 = 0 := ite_eq_left rfl
  have ha : ∀ n : ℕ, 1 ≤ n → if 5 ≤ n ∧ n ≤ r then a n < 0 else 0 < a n := by
    intro n hn
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    dsimp [a]
    rw [ite_eq_right (by omega : n ≠ 0)]
    specialize hsign n hn
    split <;> rename_i h <;> simp only [h, ↓reduceIte] at hsign
    · exact div_neg_of_neg_of_pos hsign hf
    · exact div_pos hsign hf
  have hs : ∀ t : ℝ, HasSum (fun n : ℕ => a n * t^n) (Real.exp t * F t) := by
    intro t
    refine (hsum t).congr_fun fun n => ?_
    dsimp [a]
    split <;> ring
  have hpos : 0 < a 1 := by simpa using ha 1 le_rfl
  have ht := hpow _ a 1 l hs (fun i hi => by simpa [show i = 0 by omega] using h0)
    hpos (two_changes a r h0 ha) hl hroot.1 hroot.2
  intro t ht'
  obtain ⟨hge, heq⟩ := ht t ht'
  refine ⟨nonneg_of_mul_nonneg_right hge (Real.exp_pos t), ?_⟩
  simpa only [mul_eq_zero, (Real.exp_pos t).ne', false_or] using heq

private lemma moment_formula (n : ℕ) (a b : ℝ) :
    momentAt n (a,b) = 2 * (1-a)^n + 2 * (1-b)^n + 4 * (1+a*b)^n +
      (2*a^2)^n + (2*b^2)^n := by
  simp only [momentAt, familyEnergy, Foundation.depthEnergy, ← sub_eq_add_neg, add_sub_cancel]

private lemma powerSum_eq (n : ℕ) (u v : ℝ) :
    powerSum n u v = ∑ j ∈ Finset.range n, u^j * v^(n - 1 - j) := by
  rw [geom_sum₂_comm]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma powerSum_self (n : ℕ) (u : ℝ) :
    powerSum n u u = n * u^(n-1) := by
  rw [powerSum_eq, geom_sum₂_self]

private lemma kernel_square (n : ℕ) (s : ℝ) :
    momentKernel n (square s) =
      s * ((↑(n-1) : ℝ) * (1-s)^(n-2)) - (1-s)^(n-1) +
        4*s*(n*(2*s^2)^(n-1)) := by
  simp only [momentKernel, square, powerSum_self, Nat.sub_sub]
  ring

private lemma kernel_tail {s : ℝ} (hs : 0 < s) (hs' : s < 1/2)
    (h20 : 1 < 20*s) {n : ℕ} (hn : 20 ≤ n) : 0 < momentKernel n (square s) := by
  have hn' : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (↑n*s-1) * (1-s)^(n-2) :=
    mul_pos (by nlinarith) (pow_pos (by linarith) _)
  have hnonneg : 0 ≤ 4*s*(n*(2*s^2)^(n-1)) := by positivity
  rw [kernel_square, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hu : (1-s)^(n-1) = (1-s)^(n-2) * (1-s) := by
    rw [← pow_succ, show n-2+1 = n-1 by omega]
  rw [hu]
  linarith

private lemma increasing_pow_diff (hx : 1 ≤ x) (hxy : x ≤ y) :
    Monotone (fun n : ℕ => y^n - x^n) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [pow_succ]
  have h := mul_le_mul (pow_le_pow_left₀ (show 0 ≤ x by linarith) hxy n)
    (show x-1 ≤ y-1 by linarith) (by linarith) (pow_nonneg (by linarith) n)
  linarith

private lemma moment_upper (n : ℕ) (hp : triangle p) (hz : z p < 15/1000) :
    momentAt n p ≤ 6 + 4 * (1015/1000 : ℝ)^n := by
  obtain ⟨a,b⟩ := p
  obtain ⟨ha,hab,hb⟩ := (show DepthDomain a b from hp)
  change a*b < 15/1000 at hz
  have hh (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
      2*(1-x)^n + (2*x^2)^n ≤ 3 := by
    have h₁ := pow_le_one₀ (show 0 ≤ 1-x by linarith) (show 1-x ≤ 1 by linarith) (n := n)
    have h₂ := pow_le_one₀ (show 0 ≤ 2*x^2 by positivity) (show 2*x^2 ≤ 1 by nlinarith) (n := n)
    linarith
  have hc := pow_le_pow_left₀ (show 0 ≤ 1+a*b by nlinarith) (show 1+a*b ≤ 1015/1000 by linarith) n
  rw [moment_formula]
  linarith [hh a ha (hab.trans hb), hh b (ha.trans hab) hb]

set_option maxRecDepth 4096 in
private lemma soft_tail {β : ℝ} (hs : 3/20 < s) (hs' : s < 1/2) (hβ : 0 < β)
    (hp : triangle p) (hz : z p < 15/1000)
    (h80 : 50977/10000 < 4*((1+s^2)^80 - (1015/1000 : ℝ)^80)-6)
    {n : ℕ} (hn : 80 ≤ n) :
    0 < momentAt n (square s) - momentAt n p + β * n * momentKernel n (square s) := by
  have hk := kernel_tail (by linarith : 0 < s) hs' (by linarith) (show 20 ≤ n by omega)
  have hm := increasing_pow_diff (by norm_num : (1 : ℝ) ≤ 1015/1000)
    (show (1015/1000:ℝ) ≤ 1+s^2 by nlinarith only [hs]) hn
  have hl : 4 * (1+s^2)^n ≤ momentAt n (square s) := by
    rw [square, moment_formula, ← sq]
    linarith [pow_nonneg (by linarith : 0 ≤ 1-s) n, pow_nonneg (by positivity : 0 ≤ 2*s^2) n]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht := mul_pos (mul_pos hβ hn') hk
  have big : 0 < 4*((1+s^2)^n - (1015/1000 : ℝ)^n)-6 := by
    apply lt_of_lt_of_le (lt_trans (by norm_num : (0 : ℝ) < 50977/10000) h80)
    exact sub_le_sub (mul_le_mul_of_nonneg_left hm (by norm_num)) le_rfl
  linarith only [big, hl, ht, moment_upper n hp hz]

private def softCoeff (s β : ℝ) (p : Param) (n : ℕ) :=
  momentAt n (square s) - momentAt n p + β * n * momentKernel n (square s)

private lemma soft_sum (hs : triangle (square s)) (hp : triangle p) (β t : ℝ) :
    HasSum (fun n : ℕ => if n = 0 then 0 else softCoeff s β p n * t^n / n.factorial)
      (Real.exp t * (-diagonalGap t s p + β * t * k t s)) := by
  have h := (a06.1.1 (square s) β t hs).sub (a06.1.1 p 0 t hp)
  have he : kernel t (square s) = k t s := by simp [kernel, square]
  rw [he, zero_mul, zero_mul, add_zero, ← mul_sub] at h
  have he' : gap t (square s) + β * t * k t s - gap t p =
      -diagonalGap t s p + β * t * k t s := by unfold gap diagonalGap; ring
  rw [he'] at h
  refine h.congr_fun fun n => ?_
  simp only [coeff, softCoeff, shiftedMoment]
  split <;> ring

set_option maxRecDepth 4096 in
private lemma soft_support (power : PowerSeriesSupport) (n11 : n11Spec) (n14 : n14Spec)
    (hs : squareCritical s l) (hL : softDiagonalProfile L) (hr : 0 < radial s (L s))
    (hp : triangle p) (ha : p.1 < s) (hb : s < p.2) (hz : z p < s^2)
    (he : diagonalGap (L s) s p = 0) :
    ∃ β > 0, ∀ x ≥ 0, 0 ≤ normalizedDifference s p x + β * k x s := by
  obtain ⟨⟨hs₁,hs₂⟩,_,h80⟩ := n11 s l L hs hL
  have hs' : s ∈ Ioc 0 (158/1000) := ⟨by linarith, by linarith⟩
  obtain ⟨hpos,hk,_⟩ := hL.2 s hs'
  let β := softBeta s (L s) p
  obtain ⟨hβ,hz',hhead⟩ := n14 s l L hs hL hr p hp ha hb hz he
  change 0 < β at hβ
  have hdiag : triangle (square s) := ⟨hs'.1.le, le_rfl, by change s ≤ 1/2; linarith⟩
  have hsign : ∀ n : ℕ, 1 ≤ n →
      if 5 ≤ n ∧ n ≤ 9 then softCoeff s β p n < 0 else 0 < softCoeff s β p n := by
    intro n hn
    by_cases hn' : n ≤ 79
    · exact hhead n hn hn'
    rw [ite_eq_right (by omega : ¬ (5 ≤ n ∧ n ≤ 9))]
    exact soft_tail (s := s) (n := n) (by linarith only [hs₁]) (by linarith only [hs₂]) hβ hp hz' h80 (by omega)
  have root := calibrated_root (fun x => -diagonalGap x s p) (fun x => k x s) (L s) β
    (by simp [he]) hk hβ.ne' rfl
  clear h80
  have hsupp := support_of_signs power (fun x => -diagonalGap x s p + β * x * k x s)
    (softCoeff s β p) 9 (L s) hpos (soft_sum hdiag hp β) hsign root
  refine ⟨β, hβ, fun x hx => ?_⟩
  rcases hx.eq_or_lt with h | h
  · subst x
    have h1 : 0 < softCoeff s β p 1 := by simpa using hsign 1 le_rfl
    rw [diff_eq]
    have hm (q : Param) : momentAt 1 q = E 0 q + 10 := by
      simp only [momentAt, familyEnergy, Foundation.depthEnergy, E, phi_zero, pow_one]
      ring
    simp only [softCoeff, hm, kernel_square, Nat.cast_one, Nat.sub_self, Nat.cast_zero,
      Nat.reduceSub, pow_zero] at h1
    simp only [k, gaussian, zero_mul, Real.exp_zero]
    linarith
  · have h1 := (hsupp x h).1
    rw [normalizedDifference, ite_eq_right h.ne', div_add' _ _ _ h.ne']
    exact div_nonneg (by linarith) h.le

/-! F5. Each block consists of a constant density and an optional endpoint atom. -/

private def block (a b c d u : ℝ) : Measure ℝ :=
  ENNReal.ofReal c • volume.restrict (Ioc a b) + ENNReal.ofReal d • Measure.dirac u

private lemma block_finite (a b c d u : ℝ) : IsFiniteMeasure (block a b c d u) := by
  rw [isFiniteMeasure_iff, block, add_apply, smul_apply,
    smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, measure_univ]
  simp only [smul_eq_mul, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
    ENNReal.ofReal_lt_top⟩

private lemma block_supp {d : ℝ} (ha : x ≤ a) (hb : b ≤ y) (hu : u ∈ Icc x y) :
    block a b c d u (Icc x y)ᶜ = 0 := by
  have he : (Icc x y)ᶜ ∩ Ioc a b = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
    exact fun h => h.1 ⟨ha.trans h.2.1.le,h.2.2.trans hb⟩
  rw [block, add_apply, smul_apply, smul_apply,
    Measure.restrict_apply measurableSet_Icc.compl, he, measure_empty,
    Measure.dirac_apply' _ measurableSet_Icc.compl]
  simp [hu]

private lemma phi_deriv (l x : ℝ) : HasDerivAt (phi l) (gaussian l x) x := by
  rcases eq_or_ne l 0 with h | h
  · subst l
    rw [show phi 0 = fun y => y from funext phi_zero]
    simpa [gaussian] using hasDerivAt_id' x
  have e : phi l = fun y => (Real.exp (l*y) - 1) / l := by
    ext y
    exact (eq_div_iff h).mpr ((mul_comm _ _).trans (phi_mul l y))
  rw [e]
  refine ((((hasDerivAt_id' x).const_mul l).exp.sub_const 1).div_const l).congr_deriv ?_
  unfold gaussian
  field_simp

private lemma block_integral {d : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (u l : ℝ) :
    (∫ y, gaussian l y ∂block a b c d u) = c * (phi l b - phi l a) + d * gaussian l u := by
  have hg : Continuous (gaussian l) := by unfold gaussian; fun_prop
  have hi : Integrable (gaussian l) (volume.restrict (Ioc a b)) := hg.integrableOn_Ioc
  have hj : Integrable (gaussian l) (Measure.dirac u) := integrable_dirac eNorm_lt_top
  rw [block, integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
    (hj.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hd, integral_dirac,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => phi_deriv l y) (hg.intervalIntegrable _ _)]
  rfl

private def J (s α : ℝ) (p : Param) (l : ℝ) := normalizedDifference s p l - α * radial s l

private def cuts (s a b : ℝ) : Fin 6 → ℝ := ![2*a^2-1, 2*s^2-1, -b, -s, 0, s^2]

private def blocks (s a b α : ℝ) : Fin 5 → Measure ℝ := ![
  block (2*a^2-1) (2*s^2-1) 1 (2*s*α) (2*s^2-1),
  block (2*s^2-1) (2*b^2-1) 1 0 (2*s^2-1),
  block (-b) (-s) 2 0 (-s),
  block (-s) (-a) 2 α (-s),
  block (a*b) (s^2) 4 (2*s*α) (s^2)]

private lemma block_order (ha : 0 ≤ a) (has : a < s) (hsb : s < b) (hb : b ≤ 1/2) :
    Monotone (cuts s a b) := by
  rw [Fin.monotone_iff_le_succ]
  intro i
  fin_cases i <;> norm_num [cuts] <;> nlinarith

private lemma blocks_finite (s a b α : ℝ) : ∀ i, IsFiniteMeasure (blocks s a b α i) := by
  intro i
  fin_cases i <;> exact block_finite _ _ _ _ _

private lemma block_ranges (ha : 0 ≤ a) (has : a < s) (hsb : s < b) (hb : b ≤ 1/2) (α : ℝ) :
    ∀ i : Fin 5, blocks s a b α i ((Icc (cuts s a b i.castSucc) (cuts s a b i.succ))ᶜ) = 0 := by
  intro i
  fin_cases i <;> norm_num [blocks, cuts] <;>
    apply block_supp <;> first | nlinarith | (constructor <;> nlinarith)

private lemma block_J {α : ℝ} (ha : 0 ≤ a) (has : a < s) (hsb : s < b)
    (hz : a*b < s^2) (hα : 0 < α) :
    (fun l => ∑ i : Fin 5, (-1 : ℝ)^(i : ℕ) * (∫ y, gaussian l y ∂blocks s a b α i))
      = J s α (a,b) := by
  have hs := ha.trans_lt has
  have h₁ : 2*a^2-1 ≤ 2*s^2-1 := by nlinarith
  have h₂ : 2*s^2-1 ≤ 2*b^2-1 := by nlinarith
  have h₃ := neg_le_neg hsb.le
  have h₄ := neg_le_neg has.le
  have hd : 0 ≤ 2*s*α := by positivity
  ext l
  norm_num [Fin.sum_univ_five, blocks]
  rw [block_integral h₁ (by norm_num) hd, block_integral h₂ (by norm_num) le_rfl,
    block_integral h₃ (by norm_num) le_rfl, block_integral h₄ (by norm_num) hα.le,
    block_integral hz.le (by norm_num) hd]
  norm_num [J, diff_eq, E, familyEnergy, Foundation.depthEnergy, square, radial, ← sq s]
  ring

/-- The extreme exponent on either side eventually dominates all the remaining
terms, including the linear factor from the atoms. -/
private lemma exp_dominates (hxy : x < y) (α : ℝ) :
    ∀ᶠ t : ℝ in atTop, (10+α*t) * gaussian t x < gaussian t y := by
  have hd := sub_pos.mpr hxy
  have h := (Real.tendsto_exp_div_pow_atTop 1).comp (tendsto_id.const_mul_atTop hd)
  filter_upwards [h.eventually (eventually_gt_atTop ((10+α)/(y-x))), eventually_gt_atTop 1]
    with t ht ht'
  simp only [Function.comp_apply, id_eq, pow_one] at ht
  have ht0 : 0 < t := by linarith
  rw [lt_div_iff₀ (mul_pos hd ht0), ← mul_assoc, div_mul_cancel₀ _ hd.ne'] at ht
  have ht1 : 10 + α*t < Real.exp ((y-x)*t) := by linarith
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right ht1 (gauss_pos t x))
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  ring

private lemma J_mul (s α : ℝ) (p : Param) (l : ℝ) :
    l * J s α p l = energyAt l (square s) - energyAt l p - α*l*radial s l := by
  rw [J, diff_eq, mul_sub, mul_sub, E_mul, E_mul]
  ring

private lemma J_extremes {α : ℝ} (ha : 0 ≤ a) (has : a < s) (hsb : s < b) (hb : b ≤ 1/2)
    (hz : a*b < s^2) (hα : 0 < α) :
    ∀ᶠ t : ℝ in atTop, 0 < J s α (a,b) (-t) ∧ 0 < J s α (a,b) t := by
  have hs := ha.trans_lt has
  have hab := mul_nonneg ha (hs.trans hsb).le
  have hneg : -(2*s^2-1) < -(2*a^2-1) := by nlinarith
  filter_upwards [exp_dominates hneg α, exp_dominates hz α, eventually_gt_atTop 0]
    with t hn hp ht
  have hrad (r : ℝ) : radial s r ≤ gaussian r (-s) := by
    unfold radial
    exact sub_le_self _ (mul_nonneg (by positivity) (add_pos (gauss_pos _ _) (gauss_pos _ _)).le)
  have hnegate (z : ℝ) : gaussian t (-z) = gaussian (-t) z := by simp [gaussian]
  rw [hnegate, hnegate] at hn
  constructor
  · have hrev {x y : ℝ} (h : x ≤ y) : gaussian (-t) y ≤ gaussian (-t) x :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ht.le))
    have hu : energyAt (-t) (square s) ≤ 10 * gaussian (-t) (2*s^2-1) := by
      simp only [energyAt, familyEnergy, Foundation.depthEnergy, square]
      linarith [hrev (show 2*s^2-1 ≤ -s by nlinarith),
        hrev (show 2*s^2-1 ≤ s*s by nlinarith)]
    have hv : gaussian (-t) (2*a^2-1) ≤ energyAt (-t) (a,b) := by
      simp only [energyAt, familyEnergy, Foundation.depthEnergy]
      linarith [gauss_pos (-t) (-a),gauss_pos (-t) (-b),gauss_pos (-t) (a*b),
        gauss_pos (-t) (2*b^2-1)]
    have hw := mul_le_mul_of_nonneg_left ((hrad (-t)).trans
      (hrev (show 2*s^2-1 ≤ -s by nlinarith))) (mul_pos hα ht).le
    have he := J_mul s α (a,b) (-t)
    apply pos_of_mul_pos_right _ ht.le
    linarith only [he, hu, hv, hw, hn]
  · have hu : energyAt t (a,b) ≤ 10 * gaussian t (a*b) := by
      simp only [energyAt, familyEnergy, Foundation.depthEnergy]
      linarith [gauss_mono ht.le (show -a ≤ a*b by linarith),
        gauss_mono ht.le (show -b ≤ a*b by linarith),
        gauss_mono ht.le (show 2*a^2-1 ≤ a*b by nlinarith),
        gauss_mono ht.le (show 2*b^2-1 ≤ a*b by nlinarith)]
    have hv : gaussian t (s^2) ≤ energyAt t (square s) := by
      simp only [energyAt, familyEnergy, Foundation.depthEnergy, square, ← sq s]
      linarith [gauss_pos t (-s),gauss_pos t (s^2),gauss_pos t (2*s^2-1)]
    have hw := mul_le_mul_of_nonneg_left ((hrad t).trans
      (gauss_mono ht.le (show -s ≤ a*b by linarith))) (mul_pos hα ht).le
    have he := J_mul s α (a,b) t
    apply pos_of_mul_pos_right _ ht.le
    linarith only [he, hu, hv, hw, hp]

private lemma J_root {α : ℝ} (hl : 0 < l) (hr : radial s l = 0) (he : diagonalGap l s p = 0)
    (hα : 0 < α) (hc : α = radialAlpha s l p) :
    J s α p l = 0 ∧ deriv (J s α p) l = 0 := by
  let f := fun x => -diagonalGap x s p
  have hf : f l = 0 := by simp [f,he]
  change α = deriv f l / (l * deriv (radial s) l) at hc
  have den : l * deriv (radial s) l ≠ 0 := by
    intro h
    exact hα.ne' (by rw [hc,h,div_zero])
  have df : deriv f l ≠ 0 := by
    intro h
    exact hα.ne' (by rw [hc,h,zero_div])
  have hd := (differentiableAt_of_deriv_ne_zero df).hasDerivAt
  have hd' := (differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul den)).hasDerivAt
  have hJ := ((hd.div (hasDerivAt_id' l) hl.ne').sub (hd'.const_mul α))
  have hzero : HasDerivAt (J s α p) 0 l := by
    refine (hJ.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [hf, zero_mul, sub_zero]
      rw [← (eq_div_iff den).mp hc]
      field_simp
      ring
    · filter_upwards [eventually_ne_nhds hl.ne'] with x hx
      simp [J, normalizedDifference, hx, f]
  exact ⟨by simp [J, normalizedDifference, hl.ne', he, hr], hzero.deriv⟩

private lemma radial_support (zeros : LaplaceFiveBlockZeros) (hp : RadialCompetitor s l p)
    (hsign : RadialPointSigns s l p) :
    ∃ α > 0, ∀ x ≥ 0, 0 ≤ J s α p x ∧ (J s α p x = 0 → x = l) := by
  obtain ⟨a,b⟩ := p
  let α := radialAlpha s l (a,b)
  obtain ⟨⟨ha,_,hb⟩,has,hsb,hz,hl,hr,he⟩ := hp
  change 0 ≤ a at ha
  change b ≤ 1/2 at hb
  change a < s at has
  change s < b at hsb
  change a*b < s^2 at hz
  obtain ⟨hα,hpos,hneg⟩ := hsign
  change 0 < α at hα
  change 0 < J s α (a,b) 0 at hpos
  change J s α (a,b) (-1) < 0 at hneg
  have hrc : Continuous (radial s) := by unfold radial gaussian; fun_prop
  have hcont : Continuous (J s α (a,b)) :=
    (diff_cont s _).sub (continuous_const.mul hrc)
  obtain ⟨t,⟨ht,_⟩,ht'⟩ := ((J_extremes ha has hsb hb hz hα).and
    (eventually_gt_atTop 1)).exists
  obtain ⟨r,hr',hr0⟩ := intermediate_value_Ioo' (show -t ≤ -1 by linarith)
    hcont.continuousOn (show 0 ∈ Ioo _ _ from ⟨hneg,ht⟩)
  obtain ⟨q,hq,hq0⟩ := intermediate_value_Ioo (show (-1:ℝ) ≤ 0 by norm_num)
    hcont.continuousOn (show 0 ∈ Ioo _ _ from ⟨hneg,hpos⟩)
  obtain ⟨hroot,hd⟩ := J_root hl hr he hα rfl
  have hzz := zeros (blocks s a b α) (cuts s a b) (block_order ha has hsb hb)
    (blocks_finite _ _ _ _) (block_ranges ha has hsb hb α)
  rw [block_J ha has hsb hz hα] at hzz
  have hall := (hzz r q l (hr'.2.trans hq.1) (hq.2.trans hl) hr0 hq0 hroot hd
    ⟨0,hpos.ne'⟩).1
  have hu : ∀ x ≥ 0, J s α (a,b) x = 0 → x = l := by
    intro x hx hx0
    rcases hall x hx0 with h | h | h
    · linarith [hr'.2]
    · linarith [hq.2]
    · exact h
  refine ⟨α,hα,fun x hx => ⟨?_,hu x hx⟩⟩
  by_contra! hx'
  obtain ⟨u,hu',hu0⟩ := intermediate_value_Ioo' hx hcont.continuousOn
    (show 0 ∈ Ioo _ _ from ⟨hx',hpos⟩)
  have hul := hu u hu'.1.le hu0
  obtain ⟨v,⟨_,hv⟩,hxv⟩ := ((J_extremes ha has hsb hb hz hα).and
    (eventually_gt_atTop x)).exists
  obtain ⟨w,hw,hw0⟩ := intermediate_value_Ioo hxv.le hcont.continuousOn
    (show 0 ∈ Ioo _ _ from ⟨hx',hv⟩)
  have hwl := hu w (hx.trans hw.1.le) hw0
  linarith [hu'.2,hw.1]

/-! A18 gives an inequality in the opposite direction for every retained point.
A20 turns the inequalities on the equal-energy locus into strict ones inside. -/

private lemma get_limit (spectra : SpectralLimitComparisons) (hΩ : retainedClass Ω b)
    (hb : b ∈ Ioo 0 (1/2)) (ht : t ∈ Ioc 0 b) (hacc : square t ∈ accessible Ω b) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ Limit ρ t ∧
      ∀ p ∈ Ω, z p < t^2 → G ρ (square t) ≤ G ρ p := by
  obtain ⟨seq,hseq,htend⟩ := mem_closure_iff_seq_limit.mp hacc
  obtain ⟨ρ,hρ,hneg,hm,hr,hk,hcomp⟩ :=
    spectra Ω hΩ.1 hΩ.2.1 b hb hΩ.2.2.1 t ht seq hseq htend
  have hn : ∀ᵐ l ∂ρ, 0 ≤ l := by
    simpa only [ae_iff,not_le,Iio] using hneg
  have H : Limit ρ t := ⟨⟨ht.1,ht.2.trans_lt hb.2⟩, hn, hm, hr, hk⟩
  refine ⟨ρ,hρ,H,fun p hp hz => sub_nonpos.mp ?_⟩
  rw [← (H.diff_int (hΩ.2.1 hp) hz.le).2]
  exact hcomp p hp hz

private lemma transfer [IsProbabilityMeasure ρ] (transmit : EqualEnergyTransmission)
    (shape : GaussianShape) (H : Limit ρ s) (hl : 0 < l)
    (hr : 0 ≤ radial s l) (hk : 0 ≤ k l s)
    (heq : ∀ p, triangle p → p.1 < s → s < p.2 → z p < s^2 → diagonalGap l s p = 0 →
      G ρ p ≤ G ρ (square s)) :
    ∀ p, triangle p → z p < s^2 → diagonalGap l s p < 0 → G ρ p < G ρ (square s) := by
  have hstr := fun p => straddle (p := p) H.depth.1 hl hr
  refine transmit s H.depth l hl hstr (fun _ hb => right_gap shape hl H.depth hk hb)
    (square_lower hl hr H.depth.1 le_rfl) _ H.cont (fun _ hb => H.convex hb) H.anti ?_
  intro p hp hz he
  obtain ⟨ha,hb⟩ := hstr p hp hz he.le
  exact heq p hp ha hb hz he

private lemma soft_comparison (H : Limit ρ s) (hp : triangle p) (hz : z p < s^2)
    (hsupp : ∃ β > 0, ∀ x ≥ 0, 0 ≤ normalizedDifference s p x + β * k x s) :
    G ρ p ≤ G ρ (square s) := by
  obtain ⟨β,hβ,hs⟩ := hsupp
  obtain ⟨hi,he⟩ := H.diff_int hp hz.le
  have h : 0 ≤ ∫ x, normalizedDifference s p x + β * k x s ∂ρ :=
    integral_nonneg_of_ae (H.nonneg.mono fun x hx => hs x hx)
  rw [integral_add hi (H.k_int.const_mul β), integral_const_mul, he] at h
  linarith [mul_nonpos_of_nonneg_of_nonpos hβ.le H.split]

private lemma radial_comparison [IsProbabilityMeasure ρ] (H : Limit ρ s)
    (hp : triangle p) (hz : z p < s^2)
    (hsupp : ∃ α > 0, ∀ x ≥ 0, 0 ≤ J s α p x ∧ (J s α p x = 0 → x = l)) :
    G ρ p ≤ G ρ (square s) ∧ (G ρ (square s) ≤ G ρ p → k l s ≤ 0) := by
  obtain ⟨α,hα,hs⟩ := hsupp
  obtain ⟨hi,he⟩ := H.diff_int hp hz.le
  have hj : 0 ≤ᵐ[ρ] J s α p := H.nonneg.mono fun x hx => (hs x hx).1
  have hJi : Integrable (J s α p) ρ := hi.sub (H.rad_int.const_mul α)
  have hJ : (∫ x, J s α p x ∂ρ) = G ρ (square s) - G ρ p - α * (∫ x, radial s x ∂ρ) := by
    unfold J
    rw [integral_sub hi (H.rad_int.const_mul α), integral_const_mul, he]
  have hle := integral_nonneg_of_ae hj
  have hrad := mul_nonneg hα.le H.rad
  refine ⟨by linarith, fun hge => ?_⟩
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hj hJi).mp (by linarith)
  have heq : (fun x => k x s) =ᵐ[ρ] fun _ => k l s := by
    filter_upwards [H.nonneg,hzero] with x hx hx'
    rw [(hs x hx).2 hx']
  have hk := H.split
  rw [integral_congr_ae heq] at hk
  simpa using hk

private lemma soft_necessary (spectra : SpectralLimitComparisons) (shape : GaussianShape)
    (power : PowerSeriesSupport) (transmit : EqualEnergyTransmission)
    (n11 : n11Spec) (n14 : n14Spec) (hs : squareCritical s l) (hL : softDiagonalProfile L)
    (hr : 0 < radial s (L s)) (phase : GaussianFamilyPhase s l) (hΩ : retainedClass Ω s) :
    softDeletion L s ⊆ domain \ Ω := by
  have h₁ := hs.1.1
  have h₂ := hs.1.2
  have ht : s ∈ Ioo 0 (1/2) := ⟨by linarith,by linarith⟩
  have hl : 0 < l := by linarith [hs.2.1.1]
  obtain ⟨hpos,hk,_⟩ := hL.2 s ⟨ht.1,by linarith⟩
  obtain ⟨ρ,hρ,H,hcmp⟩ := get_limit spectra hΩ ht ⟨ht.1,le_rfl⟩
    (accessible_start phase ht.1 le_rfl hΩ hl)
  have h := transfer transmit shape H hpos hr.le hk.ge fun _ hp ha hb hz he =>
    soft_comparison H hp hz (soft_support power n11 n14 hs hL hr hp ha hb hz he)
  rintro p ⟨hp,hz,hgap⟩
  exact ⟨hp,fun hmem => (hcmp p hmem hz).not_gt (h p hp hz hgap)⟩

private lemma radial_min (spectra : SpectralLimitComparisons) (shape : GaussianShape)
    (zeros : LaplaceFiveBlockZeros) (transmit : EqualEnergyTransmission)
    (n12 : n12Spec) (n13 : n13Spec) (hs : squareCritical s l) (hb : stableCritical b v)
    (hΩ : retainedClass Ω b) (ht : t ∈ Icc s b) (hacc : square t ∈ accessible Ω b)
    {q : ℝ} (hq : 0 < q) (hr : radial t q = 0) (hk : 0 ≤ k q t) :
    ∀ p ∈ Ω, p ≠ square t → 0 < diagonalGap q t p ∨ (diagonalGap q t p = 0 ∧ k q t ≤ 0) := by
  have hb' : b ∈ Ioo 0 (1/2) := ⟨by linarith [hb.1.1],by linarith [hb.1.2]⟩
  have ht' : t ∈ Ioc 0 b := ⟨by linarith [hs.1.1,ht.1],ht.2⟩
  obtain ⟨ρ,hρ,H,hcmp⟩ := get_limit spectra hΩ hb' ht' hacc
  have heq : ∀ p, triangle p → p.1 < t → t < p.2 → z p < t^2 → diagonalGap q t p = 0 →
      G ρ p ≤ G ρ (square t) ∧ (G ρ (square t) ≤ G ρ p → k q t ≤ 0) := by
    intro p hp ha hc hz hgap
    have hcomp : RadialCompetitor t q p := ⟨hp,ha,hc,hz,hq,hr,hgap⟩
    have hsign : RadialPointSigns t q p := by
      by_cases hnear : NearDiagonal t p
      · exact n12 s l b v hs hb t ht q p hk hcomp hnear
      · exact n13 s l b v hs hb t ht q p hcomp hnear
    exact radial_comparison H hp hz (radial_support zeros hcomp hsign)
  have hstrict := transfer transmit shape H hq hr.ge hk
    fun p hp ha hc hz he => (heq p hp ha hc hz he).1
  intro p hp hne
  have htri := hΩ.2.1 hp
  rcases lt_or_ge (z p) (t^2) with hz | hz
  · have hgap : 0 ≤ diagonalGap q t p :=
      le_of_not_gt fun h => (hcmp p hp hz).not_gt (hstrict p htri hz h)
    rcases hgap.eq_or_lt with he | he
    · obtain ⟨ha,hc⟩ := straddle ht'.1 hq hr.ge htri hz he.ge
      exact Or.inr ⟨he.symm,(heq p htri ha hc hz he.symm).2 (hcmp p hp hz)⟩
    · exact Or.inl he
  · exact Or.inl (high_gap shape hq H.depth hk hr htri hz hne)

/-! First radial root above the soft index. For rightward continuation we
only need positive values arbitrarily close on the left of this root. -/

private lemma radial_anti (hv : 0 < v) (ha : 0 ≤ a) (hab : a < b) :
    radial b v < radial a v := by
  have hsq := pow_le_pow_left₀ ha hab.le 2
  have h₁ : gaussian v (-b) < gaussian v (-a) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (neg_lt_neg hab) hv)
  unfold radial
  rw [sub_eq_add_neg, sub_eq_add_neg]
  apply add_lt_add_of_lt_of_le h₁
  apply neg_le_neg
  exact mul_le_mul (by linarith)
    (add_le_add (gauss_mono hv.le hsq) (gauss_mono hv.le (by linarith)))
    (add_nonneg (gauss_pos _ _).le (gauss_pos _ _).le) (by linarith)

private lemma large_index (ht : 0 < t) (l : ℝ) :
    ∃ m > l, radial t m < 0 ∧ 0 < k m t := by
  obtain ⟨m,hm⟩ := exists_gt (max l (max (1/t) (1/(2*t*t^2))))
  obtain ⟨hml,h₁,h₂⟩ := (show l < m ∧ 1/t < m ∧ 1/(2*t*t^2) < m by
    simpa only [max_lt_iff] using hm)
  have hm0 := (by positivity : 0 < 1/t).trans h₁
  rw [div_lt_iff₀ ht] at h₁
  rw [div_lt_iff₀ (by positivity)] at h₂
  refine ⟨m,hml,?_,?_⟩
  · have hne := gauss_mono hm0.le (show -t ≤ 0 by linarith)
    have hzero : gaussian m 0 = 1 := by simp [gaussian]
    rw [hzero] at hne
    have h : m*t^2 + 1 ≤ gaussian m (t^2) := Real.add_one_le_exp _
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*t)
    unfold radial
    linarith [mul_pos (by positivity : 0 < 2*t) (gauss_pos m (2*t^2-1))]
  · unfold k
    exact add_pos (mul_pos (sub_pos.mpr h₁) (gauss_pos _ _))
      (mul_pos (by positivity) (gauss_pos _ _))

private lemma first_root (hL : softDiagonalProfile L) (ht : t ∈ Ioc 0 (158/1000))
    (hr : 0 < radial t (L t)) :
    ∃ q > 0, radial t q = 0 ∧ 0 < k q t ∧
      ∀ u < q, ∃ v ∈ Ioo u q, 0 < v ∧ 0 < radial t v := by
  obtain ⟨hl,_,_,honly⟩ := hL.2 t ht
  obtain ⟨m,hm,hneg,hpos⟩ := large_index ht.1 (L t)
  have hc : Continuous (radial t) := by unfold radial gaussian; fun_prop
  have hn : (Icc (L t) m ∩ {x | radial t x = 0}).Nonempty := by
    obtain ⟨q,hq,he⟩ := intermediate_value_Icc' hm.le hc.continuousOn
      (show 0 ∈ Icc _ _ from ⟨hneg.le,hr.le⟩)
    exact ⟨q,hq,he⟩
  obtain ⟨q,⟨⟨hq,hqm⟩,he⟩,hleast⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hc continuous_const)).exists_isLeast hn
  change radial t q = 0 at he
  have hlq : L t < q := hq.lt_of_ne (by intro h; rw [← h] at he; exact hr.ne' he)
  have hq0 := hl.trans hlq
  refine ⟨q,hq0,he,?_,?_⟩
  · by_contra! hk
    have hc' : Continuous (fun x => k x t) := by unfold k gaussian; fun_prop
    obtain ⟨x,hx,hx0⟩ := intermediate_value_Icc hqm hc'.continuousOn
      (show 0 ∈ Icc _ _ from ⟨hk,hpos.le⟩)
    exact (hlq.trans_le hx.1).ne' ((honly x (hq0.trans_le hx.1)).mp hx0)
  · intro u hu
    obtain ⟨v,hv,hvq⟩ := exists_between (max_lt hu hlq)
    obtain ⟨huv,hlv⟩ := max_lt_iff.mp hv
    refine ⟨v,⟨huv,hvq⟩,hl.trans hlv,?_⟩
    by_contra! hneg'
    obtain ⟨x,hx,hx0⟩ := intermediate_value_Icc' hlv.le hc.continuousOn
      (show 0 ∈ Icc _ _ from ⟨hneg',hr.le⟩)
    exact hvq.not_ge ((hleast (show x ∈ _ from ⟨⟨hx.1,hx.2.trans (hvq.le.trans hqm)⟩,hx0⟩)).trans hx.2)

/-- At a strict minimum, either there is a strict gap or the whole fiber
has a square minimum. Both alternatives persist on an open neighborhood. -/
private def good (r : Param) (p : Param) : Prop :=
  0 < diagonalGap r.2 r.1 p ∨
    Real.sqrt (z p) ∈ Ioo 0 (1/2) ∧ 0 < k r.2 (Real.sqrt (z p))

private lemma good_open : IsOpen {w : Param × Param | good w.1 w.2} := by
  have h₁ : Continuous (fun w : Param × Param => diagonalGap w.1.2 w.1.1 w.2) := by
    unfold diagonalGap energyAt familyEnergy Foundation.depthEnergy square gaussian
    fun_prop
  have h₂ : Continuous (fun w : Param × Param => Real.sqrt (z w.2)) := by unfold z; fun_prop
  have h₃ : Continuous (fun w : Param × Param => k w.1.2 (Real.sqrt (z w.2))) := by
    unfold k gaussian z
    fun_prop
  exact (isOpen_lt (continuous_const (y := (0:ℝ))) h₁).union
    (((isOpen_Ioo (a := (0:ℝ)) (b := 1/2)).preimage h₂).inter (isOpen_lt (continuous_const (y := (0:ℝ))) h₃))

private lemma uniform_good (hc : IsCompact Ω) (ht : t ∈ Ioo 0 (1/2)) (hk : 0 < k l t)
    (hmin : ∀ p ∈ Ω, p ≠ square t → 0 < diagonalGap l t p) :
    ∀ᶠ r in 𝓝 (t,l), ∀ p ∈ Ω, good r p := by
  apply hc.eventually_forall_of_forall_eventually
  intro p hp
  apply good_open.mem_nhds
  rcases eq_or_ne p (square t) with h | h
  · subst p
    apply Or.inr
    simpa only [z, square, ← sq t, Real.sqrt_sq ht.1.le] using And.intro ht hk
  · exact Or.inl (hmin p hp h)

private lemma min_of_good (shape : GaussianShape) (hΩ : retainedClass Ω b) (hs : s ∈ Ioo 0 b)
    (hl : 0 < l) (hr : radial s l = 0) (hgood : ∀ p ∈ Ω, good (s,l) p) :
    isMinOn (gaussian l) Ω (square s) := by
  refine ⟨hΩ.2.2.1 ⟨s,⟨hs.1.le,hs.2.le⟩,rfl⟩,fun p hp => ?_⟩
  rcases eq_or_ne p (square s) with h | h
  · exact h.symm ▸ le_rfl
  have htri := hΩ.2.1 hp
  rcases hgood p hp with hgap | ⟨ht,hk⟩
  · exact (sub_pos.mp hgap).le
  · have hz := Real.sq_sqrt (z_range htri).1
    exact (sub_pos.mp (high_gap shape hl ht hk.le hr htri hz.le h)).le

private lemma advance (shape : GaussianShape) (hΩ : retainedClass Ω b)
    (ht : t ∈ Ioo 0 b) (hb : b < 1/2) (hl : 0 < l)
    (hr : radial t l = 0) (hk : 0 < k l t)
    (hleft : ∀ u < l, ∃ v ∈ Ioo u l, 0 < v ∧ 0 < radial t v)
    (hmin : ∀ p ∈ Ω, p ≠ square t → 0 < diagonalGap l t p) :
    square ⁻¹' accessible Ω b ∈ 𝓝[>] t := by
  have hc := compact_domain.of_isClosed_subset hΩ.1 hΩ.2.1
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp
    (uniform_good hc ⟨ht.1,ht.2.trans hb⟩ hk hmin)
  obtain ⟨u,w,⟨hu,hw⟩,hvw⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨v,⟨huv,hvl⟩,hv,hv'⟩ := hleft u hu
  have hd : Continuous (fun x => radial x v) := by unfold radial gaussian; fun_prop
  have hrad : ∀ᶠ x in 𝓝 t, 0 < radial x v := hd.continuousAt.eventually (lt_mem_nhds hv')
  filter_upwards [Ioo_mem_nhdsGT ht.2, mem_nhdsWithin_of_mem_nhds hU,
    hrad.filter_mono nhdsWithin_le_nhds] with x hx hxU hxv
  have hxl := (radial_anti hl ht.1.le hx.1).trans_eq hr
  have hcont : Continuous (radial x) := by unfold radial gaussian; fun_prop
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc' hvl.le hcont.continuousOn
    (show 0 ∈ Icc _ _ from ⟨hxl.le,hxv.le⟩)
  have hq0 := hv.trans_le hq.1
  have hx' : x ∈ Ioo 0 b := ⟨ht.1.trans hx.1,hx.2⟩
  have hgood : ∀ p ∈ Ω, good (x,q) p :=
    hUV (show (x,q) ∈ U ×ˢ V from ⟨hxU,hvw ⟨huv.trans_le hq.1,hq.2.trans_lt hw⟩⟩)
  exact accessible_of_min hΩ hx' hq0 (min_of_good shape hΩ hx' hq0 he hgood)

private lemma stable_necessary (spectra : SpectralLimitComparisons) (shape : GaussianShape)
    (zeros : LaplaceFiveBlockZeros) (transmit : EqualEnergyTransmission)
    (n12 : n12Spec) (n13 : n13Spec) (hs : squareCritical s l) (hb : stableCritical b v)
    (hL : softDiagonalProfile L) (hpos : ∀ t ∈ Ioo 0 b, 0 < radial t (L t))
    (phase : GaussianFamilyPhase s l) (hΩ : retainedClass Ω b) :
    stableDeletion b v ⊆ domain \ Ω := by
  have hs0 : 0 < s := by linarith [hs.1.1]
  have hl : 0 < l := by linarith [hs.2.1.1]
  have hsb : s < b := by linarith [hs.1.2,hb.1.1]
  have hb' : b < 1/2 := by linarith [hb.1.2]
  have hv : 0 < v := by linarith [hb.2.1.1]
  have hmin {t : ℝ} := radial_min (t := t) spectra shape zeros transmit n12 n13 hs hb hΩ
  have hall : Icc s b ⊆ square ⁻¹' accessible Ω b := by
    have hc : IsClosed (square ⁻¹' accessible Ω b) :=
      (show IsClosed (accessible Ω b) from isClosed_closure).preimage square_cont
    apply (hc.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
      (accessible_start phase hs0 hsb.le hΩ hl)
    rintro t ⟨hacc,hst,htb⟩
    have ht : t ∈ Ioo 0 b := ⟨hs0.trans_le hst,htb⟩
    have ht' : t ∈ Ioc 0 (158/1000) := ⟨ht.1,by linarith [hb.1.2]⟩
    obtain ⟨q,hq,hr,hk,hleft⟩ := first_root hL ht' (hpos t ht)
    refine advance shape hΩ ht hb' hq hr hk hleft fun p hp hne => ?_
    exact (hmin ⟨hst,htb.le⟩ hacc hq hr hk.le p hp hne).resolve_right fun h => hk.not_ge h.2
  have hbmem : b ∈ Icc s b := ⟨hsb.le,le_rfl⟩
  rintro p ⟨hp,hgap⟩
  refine ⟨hp,fun hmem => ?_⟩
  have hne : p ≠ square b := by
    intro h
    simp [h,diagonalGap] at hgap
  rcases hmin hbmem (hall hbmem) hv hb.2.2.1 hb.2.2.2.ge p hmem hne with h | h
  · exact hgap.asymm h
  · exact hgap.ne h.1

end A21

theorem a21 : a21Spec := by
  intro spectra shape _axes power zeros transmit n11 n12 n13 n14
    s l b v L hs hb hL _hLb hpos phase
  have hs' : s ∈ Ioo 0 b := ⟨by linarith [hs.1.1],by linarith [hs.1.2,hb.1.1]⟩
  exact ⟨fun _ hΩ => A21.stable_necessary spectra shape zeros transmit n12 n13 hs hb hL hpos phase hΩ,
    fun _ hΩ => A21.soft_necessary spectra shape power transmit n11 n14 hs hL (hpos s hs') phase hΩ⟩

end

end FivePointMonotone.Solutions.PhaseDiagram.Domain

import FivePointMonotone.TaskStatements.Riesz
import FivePointMonotone.Solutions.Foundation.F1
import FivePointMonotone.Solutions.Riesz.RZ17
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RZ-9. Negative Riesz exponents via the rational kernel

For `0 < α < 1` put `J(a, b) = ∫₀^∞ v^α ((a + v)⁻¹ - (b + v)⁻¹) dv`.  It is additive,
`J(a, c) = J(a, b) + J(b, c)`, and homogeneous, `J(λa, λb) = λ^α J(a, b)`; these two facts force
`J(a, 4) = κ (4^α - a^α)` with `κ > 0`, without differentiating under the integral (R30).
With `a = 2 - 2t = 4 - q`, the negative Riesz energy is an integral over `v > 0` of the rational
kernel energies at `u = 4 + v`, so RZ-17 gives the comparison and its equality case.
-/

namespace FivePointMonotone.Solutions.Riesz

open FivePointMonotone FivePointMonotone.Foundation FivePointMonotone.Riesz
open MeasureTheory Set

noncomputable section

/-- The integrand `v^α ((a + v)⁻¹ - (b + v)⁻¹)`. -/
def rz9g (α a b v : ℝ) : ℝ := v ^ α * ((a + v)⁻¹ - (b + v)⁻¹)

/-- `J(a, b) = ∫₀^∞ v^α ((a + v)⁻¹ - (b + v)⁻¹) dv`. -/
def rz9J (α a b : ℝ) : ℝ := ∫ v in Ioi (0 : ℝ), rz9g α a b v

theorem rz9_int {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (rz9g α a b) (Ioi 0) := by
  have hcont : ContinuousOn (rz9g α a b) (Ici 0) := by
    intro v hv
    have hv' : (0 : ℝ) ≤ v := hv
    apply ContinuousAt.continuousWithinAt
    unfold rz9g
    refine (Real.continuousAt_rpow_const _ _ (Or.inr hα0.le)).mul (ContinuousAt.sub ?_ ?_)
    · exact (continuousAt_const.add continuousAt_id).inv₀ (by simp; linarith)
    · exact (continuousAt_const.add continuousAt_id).inv₀ (by simp; linarith)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · exact ((hcont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · have hdom : IntegrableOn (fun v : ℝ => |b - a| * v ^ (α - 2)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    refine hdom.mono' ((hcont.mono fun v hv => Set.mem_Ici.2 (le_of_lt (lt_trans one_pos hv))).aestronglyMeasurable
      measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
    have hv1 : 1 < v := hv
    have hv0 : 0 < v := by linarith
    have hva : 0 < v ^ α := Real.rpow_pos_of_pos hv0 α
    have hpow : v ^ (α - 2) = v ^ α / v ^ 2 := by
      rw [Real.rpow_sub hv0, Real.rpow_two]
    have hfrac : (a + v)⁻¹ - (b + v)⁻¹ = (b - a) / ((a + v) * (b + v)) := by
      field_simp
      ring
    rw [Real.norm_eq_abs, hpow]
    unfold rz9g
    rw [hfrac, abs_mul, abs_of_pos hva, abs_div, abs_of_pos (by positivity : 0 < (a + v) * (b + v))]
    have hden : v ^ 2 ≤ (a + v) * (b + v) := by nlinarith
    calc v ^ α * (|b - a| / ((a + v) * (b + v))) ≤ v ^ α * (|b - a| / v ^ 2) := by
          gcongr
      _ = |b - a| * (v ^ α / v ^ 2) := by ring

theorem rz9_add {α a b c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    rz9J α a c = rz9J α a b + rz9J α b c := by
  unfold rz9J
  rw [← integral_add (rz9_int hα0 hα1 ha hb) (rz9_int hα0 hα1 hb hc)]
  exact setIntegral_congr_fun measurableSet_Ioi fun v _ => by unfold rz9g; ring

theorem rz9_self (α a : ℝ) : rz9J α a a = 0 := by
  unfold rz9J rz9g
  simp

theorem rz9_scale {α a b l : ℝ} (hl : 0 < l) :
    rz9J α (l * a) (l * b) = l ^ α * rz9J α a b := by
  have h := integral_comp_mul_left_Ioi (rz9g α (l * a) (l * b)) 0 hl
  rw [mul_zero] at h
  have hpt : EqOn (fun x => rz9g α (l * a) (l * b) (l * x)) (fun x => l ^ α * l⁻¹ * rz9g α a b x)
      (Ioi 0) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    simp only [rz9g]
    rw [Real.mul_rpow hl.le hx0.le, ← mul_add, ← mul_add, mul_inv, mul_inv]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, smul_eq_mul] at h
  unfold rz9J
  have hl' : l ≠ 0 := hl.ne'
  calc ∫ v in Ioi 0, rz9g α (l * a) (l * b) v
      = l * (l⁻¹ * ∫ v in Ioi 0, rz9g α (l * a) (l * b) v) := by field_simp
    _ = l * (l ^ α * l⁻¹ * ∫ v in Ioi 0, rz9g α a b v) := by rw [← h]
    _ = l ^ α * ∫ v in Ioi 0, rz9g α a b v := by field_simp

theorem rz9_pos {α a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a) (hab : a < b) :
    0 < rz9J α a b := by
  unfold rz9J
  have hint := rz9_int hα0 hα1 ha (by linarith : 0 < b)
  have hpos : ∀ v ∈ Ioi (0 : ℝ), 0 < rz9g α a b v := by
    intro v hv
    have hv0 : (0 : ℝ) < v := hv
    unfold rz9g
    refine mul_pos (Real.rpow_pos_of_pos hv0 α) (sub_pos.2 ?_)
    exact (inv_lt_inv₀ (by linarith) (by linarith)).2 (by linarith)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => (hpos v hv).le) hint]
  have hs : Function.support (rz9g α a b) ∩ Ioi 0 = Ioi 0 := by
    ext v
    exact ⟨fun h => h.2, fun hv => ⟨(hpos v hv).ne', hv⟩⟩
  rw [hs, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- The integral representation `J(a, 4) = κ (4^α - a^α)` with `κ > 0`. -/
theorem rz9_rep {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ a : ℝ, 0 < a → rz9J α a 4 = κ * (4 ^ α - a ^ α) := by
  have hfe : ∀ x y : ℝ, 0 < x → 0 < y → rz9J α (y * x) 1 = y ^ α * rz9J α x 1 + rz9J α y 1 := by
    intro x y hx hy
    rw [rz9_add hα0 hα1 (mul_pos hy hx) hy one_pos]
    congr 1
    have := rz9_scale (α := α) (a := x) (b := 1) hy
    rwa [mul_one] at this
  have hsym : ∀ x : ℝ, 0 < x →
      rz9J α x 1 * (1 - 2 ^ α) = rz9J α 2 1 * (1 - x ^ α) := by
    intro x hx
    have h1 := hfe x 2 hx two_pos
    have h2 := hfe 2 x two_pos hx
    rw [mul_comm 2 x] at h1
    linarith
  have h2α : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα0
  have hG2 : rz9J α 2 1 < 0 := by
    have h := rz9_add hα0 hα1 two_pos one_pos two_pos
    have hp := rz9_pos hα0 hα1 one_pos one_lt_two
    rw [rz9_self] at h
    linarith
  set κ := rz9J α 2 1 / (1 - 2 ^ α) with hκ
  have hκpos : 0 < κ := div_pos_of_neg_of_neg hG2 (by linarith)
  have hG : ∀ x : ℝ, 0 < x → rz9J α x 1 = κ * (1 - x ^ α) := by
    intro x hx
    have h := hsym x hx
    rw [hκ]
    field_simp [show (1 : ℝ) - 2 ^ α ≠ 0 by linarith]
    linarith
  refine ⟨κ, hκpos, fun a ha => ?_⟩
  have h14 : rz9J α 1 4 = -rz9J α 4 1 := by
    have h := rz9_add hα0 hα1 one_pos (by norm_num : (0 : ℝ) < 4) one_pos
    rw [rz9_self] at h
    linarith
  rw [rz9_add hα0 hα1 ha one_pos (by norm_num : (0 : ℝ) < 4), h14, hG a ha,
    hG 4 (by norm_num)]
  ring

/-! ### The comparison through the rational kernel -/

theorem rz9_tbp_cong : Congruent tbp tbp :=
  ⟨1, 1, by simp, fun i => by simp⟩

theorem rz9_edge_pos {Z : Config} (hZ : Valid Z) {p : Fin 5 × Fin 5} (hp : p ∈ pairs) :
    0 < 2 - 2 * ip Z p.1 p.2 := by
  have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
  have := FivePointMonotone.Solutions.Foundation.f1.bounds Z hZ p.1 p.2 hne
  linarith [this.2]

/-- The energy as `κ⁻¹ ∫ F - 10·4^α`. -/
theorem rz9_energy {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ)
    (hrep : ∀ a : ℝ, 0 < a → rz9J α a 4 = κ * (4 ^ α - a ^ α)) {Z : Config} (hZ : Valid Z) :
    energy (fun t => -(2 - 2 * t) ^ α) Z =
      κ⁻¹ * (∫ v in Ioi (0 : ℝ), ∑ p ∈ pairs, rz9g α (2 - 2 * ip Z p.1 p.2) 4 v) - 10 * 4 ^ α := by
  have hcard : pairs.card = 10 := by decide
  rw [integral_finsetSum _ fun p hp => rz9_int hα0 hα1 (rz9_edge_pos hZ hp) (by norm_num)]
  unfold energy
  have hterm : ∀ p ∈ pairs, -(2 - 2 * ip Z p.1 p.2) ^ α =
      κ⁻¹ * rz9J α (2 - 2 * ip Z p.1 p.2) 4 - 4 ^ α := by
    intro p hp
    rw [hrep _ (rz9_edge_pos hZ hp)]
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    hcard, nsmul_eq_mul]
  unfold rz9J
  push_cast
  ring

theorem rz9_compare (h17 : RationalKernelMinimum) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Y : Config} (hY : Valid Y) :
    energy (fun t => -(2 - 2 * t) ^ α) tbp ≤ energy (fun t => -(2 - 2 * t) ^ α) Y ∧
      (energy (fun t => -(2 - 2 * t) ^ α) Y = energy (fun t => -(2 - 2 * t) ^ α) tbp →
        Congruent Y tbp) := by
  have hval := FivePointMonotone.Solutions.Foundation.f1.tbpValid
  obtain ⟨κ, hκ, hrep⟩ := rz9_rep hα0 hα1
  -- the rational kernel facts from RZ-17
  have hmin : ∀ u : ℝ, 4 ≤ u →
      energy (rationalKernel u) tbp ≤ energy (rationalKernel u) Y := fun u hu =>
    ((h17 u hu tbp).2 ⟨hval, rz9_tbp_cong⟩).2 Y hY
  have heq : ∀ u : ℝ, 4 ≤ u →
      energy (rationalKernel u) Y = energy (rationalKernel u) tbp → Congruent Y tbp := by
    intro u hu h
    refine ((h17 u hu Y).1 ⟨hY, fun Z hZ => ?_⟩).2
    rw [h]
    exact ((h17 u hu tbp).2 ⟨hval, rz9_tbp_cong⟩).2 Z hZ
  -- the integrands
  set F : Config → ℝ → ℝ := fun Z v => ∑ p ∈ pairs, rz9g α (2 - 2 * ip Z p.1 p.2) 4 v with hF
  have hFint : ∀ Z : Config, Valid Z → IntegrableOn (F Z) (Ioi 0) := fun Z hZ =>
    integrable_finsetSum _ fun p hp => rz9_int hα0 hα1 (rz9_edge_pos hZ hp) (by norm_num)
  have hdiff : ∀ v : ℝ, 0 < v → F Y v - F tbp v =
      v ^ α * (energy (rationalKernel (4 + v)) Y - energy (rationalKernel (4 + v)) tbp) := by
    intro v hv
    simp only [hF, rz9g, energy, rationalKernel]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : 4 + v - (2 + 2 * ip Y p.1 p.2) = 2 - 2 * ip Y p.1 p.2 + v := by ring
    have h2 : 4 + v - (2 + 2 * ip tbp p.1 p.2) = 2 - 2 * ip tbp p.1 p.2 + v := by ring
    rw [h1, h2]
    ring
  have hnn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ F Y v - F tbp v := by
    intro v hv
    have hv0 : (0 : ℝ) < v := hv
    rw [hdiff v hv0]
    exact mul_nonneg (Real.rpow_pos_of_pos hv0 α).le
      (sub_nonneg.2 (hmin (4 + v) (by linarith)))
  have hEdiff : energy (fun t => -(2 - 2 * t) ^ α) Y - energy (fun t => -(2 - 2 * t) ^ α) tbp =
      κ⁻¹ * ∫ v in Ioi (0 : ℝ), (F Y v - F tbp v) := by
    rw [rz9_energy hα0 hα1 hκ hrep hY, rz9_energy hα0 hα1 hκ hrep hval,
      integral_sub (hFint Y hY) (hFint tbp hval)]
    ring
  have hint0 : 0 ≤ ∫ v in Ioi (0 : ℝ), (F Y v - F tbp v) :=
    setIntegral_nonneg measurableSet_Ioi hnn
  refine ⟨?_, fun hE => ?_⟩
  · have : 0 ≤ κ⁻¹ * ∫ v in Ioi (0 : ℝ), (F Y v - F tbp v) :=
      mul_nonneg (inv_pos.2 hκ).le hint0
    linarith
  · by_contra hc
    have hposv : ∀ v ∈ Ioi (0 : ℝ), 0 < F Y v - F tbp v := by
      intro v hv
      have hv0 : (0 : ℝ) < v := hv
      rw [hdiff v hv0]
      refine mul_pos (Real.rpow_pos_of_pos hv0 α) (sub_pos.2 ?_)
      refine lt_of_le_of_ne (hmin (4 + v) (by linarith)) fun h => hc ?_
      exact heq (4 + v) (by linarith) h.symm
    have hipos : 0 < ∫ v in Ioi (0 : ℝ), (F Y v - F tbp v) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => (hposv v hv).le)
        ((hFint Y hY).sub (hFint tbp hval))]
      have hs : Function.support (fun v => F Y v - F tbp v) ∩ Ioi 0 = Ioi 0 := by
        ext v
        exact ⟨fun h => h.2, fun hv => ⟨(hposv v hv).ne', hv⟩⟩
      rw [hs, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    have : 0 < κ⁻¹ * ∫ v in Ioi (0 : ℝ), (F Y v - F tbp v) := mul_pos (inv_pos.2 hκ) hipos
    linarith

/-- RZ-9, assuming the rational-kernel classification of RZ-17. -/
theorem rz9_of (h17 : RationalKernelMinimum) : NegativePhaseTransition := by
  intro s hs1 hs2 X
  have hα0 : 0 < -s / 2 := by linarith
  have hα1 : -s / 2 < 1 := by linarith
  have hpot : negativePotential s = fun t => -(2 - 2 * t) ^ (-s / 2) := by
    funext t
    simp only [negativePotential, positivePotential, Real.rpow_eq_pow]
  have hval := FivePointMonotone.Solutions.Foundation.f1.tbpValid
  rw [hpot]
  constructor
  · rintro ⟨hX, hmin⟩
    refine ⟨hX, ?_⟩
    obtain ⟨hle, heq⟩ := rz9_compare h17 hα0 hα1 hX
    exact heq (le_antisymm (hmin tbp hval) hle)
  · rintro ⟨hX, hcong⟩
    refine ⟨hX, fun Y hY => ?_⟩
    rw [FivePointMonotone.Solutions.Foundation.f1.congruentEnergy _ X tbp hcong]
    exact (rz9_compare h17 hα0 hα1 hY).1

/-- RZ-9. -/
theorem rz9 : NegativePhaseTransition := rz9_of rz17

end

end FivePointMonotone.Solutions.Riesz

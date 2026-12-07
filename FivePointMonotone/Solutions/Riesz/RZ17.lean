import FivePointMonotone.TaskStatements.Riesz
import FivePointMonotone.Solutions.Foundation.F1
import FivePointMonotone.Solutions.Foundation.F12
import FivePointMonotone.Solutions.Foundation.F3Bound2
import FivePointMonotone.Solutions.Foundation.F3Bound3
import FivePointMonotone.Solutions.Foundation.F3Cross2A
import FivePointMonotone.Solutions.Foundation.F3Cross2B
import FivePointMonotone.Solutions.Foundation.F3Cross2C
import FivePointMonotone.Solutions.Foundation.F3Cross2D
import FivePointMonotone.Solutions.Foundation.F3Cross3A
import FivePointMonotone.Solutions.Foundation.F3Cross3B
import FivePointMonotone.Solutions.Foundation.F3Cross3C
import FivePointMonotone.Solutions.Foundation.F3Cross3D
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RZ-17. The rational resolvent kernel

For `u ≥ 4` the kernel `t ↦ (u - q)⁻¹`, `q = 2 + 2t`, is bounded below by the quartic
`D(u, q) / W(u)` with `W(q) = q (q - 1)² (q - 2)²`, with equality at `q ∈ {0, 1, 2}`, i.e. on every
edge of the triangular bipyramid (R29).  After subtracting the value at `q = 0`, the quartic is the
mixed kernel `K(q)` plus nonnegative multiples of `q`, `q²`, `q³`, so F-12 and the moment bounds
give the comparison, strictly unless the configuration is the bipyramid.

Only the second and third moment bounds of F-3 are used, so the closed theorem imports just the
F-3 modules for those two moments and not the fourth-moment certificate.
-/

namespace FivePointMonotone.Solutions.Riesz

open FivePointMonotone FivePointMonotone.Foundation FivePointMonotone.Riesz
open FivePointMonotone.Solutions.Foundation

noncomputable section

/-- `W(q) = q (q - 1)² (q - 2)²`. -/
def rz17W (q : ℝ) : ℝ := q * (q - 1) ^ 2 * (q - 2) ^ 2

/-- The quotient `(W(u) - W(q)) / (u - q)`, a quartic in `q`. -/
def rz17D (u q : ℝ) : ℝ :=
  (u ^ 4 + u ^ 3 * q + u ^ 2 * q ^ 2 + u * q ^ 3 + q ^ 4) -
    6 * (u ^ 3 + u ^ 2 * q + u * q ^ 2 + q ^ 3) + 13 * (u ^ 2 + u * q + q ^ 2) -
      12 * (u + q) + 4

theorem rz17_W_sub (u q : ℝ) : rz17W u - (u - q) * rz17D u q = rz17W q := by
  unfold rz17W rz17D
  ring

/-- R29: the quartic minus its value at `0` is `K(q)` plus nonnegative lower moments. -/
theorem rz17_D_split (u q : ℝ) :
    rz17D u q = rz17D u 0 + mixedKernel q + (u - 4) * q ^ 3 +
      ((u - 4) ^ 2 + 2 * (u - 4)) * q ^ 2 + ((u - 4) ^ 3 + 6 * (u - 4) ^ 2 + 13 * (u - 4)) * q := by
  unfold rz17D mixedKernel
  ring

theorem rz17_W_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ rz17W q := by
  unfold rz17W
  positivity

theorem rz17_W_pos {u : ℝ} (hu : 4 ≤ u) : 0 < rz17W u := by
  unfold rz17W
  have h1 : 0 < (u - 1) ^ 2 := by nlinarith
  have h2 : 0 < (u - 2) ^ 2 := by nlinarith
  have h0 : 0 < u := by linarith
  positivity

/-- The rational kernel dominates the quartic on the physical interval, with equality when
`W(q) = 0`. -/
theorem rz17_edge {u t : ℝ} (hu : 4 ≤ u) (ht : t ∈ Set.Ico (-1 : ℝ) 1) :
    rz17D u (2 * (1 + t)) / rz17W u ≤ rationalKernel u t ∧
      (rz17W (2 * (1 + t)) = 0 → rationalKernel u t = rz17D u (2 * (1 + t)) / rz17W u) := by
  have hW := rz17_W_pos hu
  have hq : 0 < u - 2 * (1 + t) := by linarith [ht.2]
  have hsub := rz17_W_sub u (2 * (1 + t))
  unfold rationalKernel
  rw [show u - (2 + 2 * t) = u - 2 * (1 + t) by ring]
  refine ⟨?_, fun h0 => ?_⟩
  · rw [div_le_iff₀ hW, ← div_eq_inv_mul, le_div_iff₀ hq]
    have := rz17_W_nonneg (show 0 ≤ 2 * (1 + t) by linarith [ht.1])
    nlinarith
  · rw [h0] at hsub
    field_simp
    linarith

theorem rz17_pairs_card : pairs.card = 10 := by decide

/-- Summing the quartic over the ten edges. -/
theorem rz17_sum (X : Config) (u : ℝ) :
    ∑ p ∈ pairs, rz17D u (2 * (1 + ip X p.1 p.2)) =
      10 * rz17D u 0 + mixedEnergy X + 8 * (u - 4) * moment 3 X +
        4 * ((u - 4) ^ 2 + 2 * (u - 4)) * moment 2 X +
          2 * ((u - 4) ^ 3 + 6 * (u - 4) ^ 2 + 13 * (u - 4)) * moment 1 X := by
  have h : ∀ p ∈ pairs, rz17D u (2 * (1 + ip X p.1 p.2)) =
      rz17D u 0 + mixedKernel (2 * (1 + ip X p.1 p.2)) +
        8 * (u - 4) * (1 + ip X p.1 p.2) ^ 3 +
          4 * ((u - 4) ^ 2 + 2 * (u - 4)) * (1 + ip X p.1 p.2) ^ 2 +
            2 * ((u - 4) ^ 3 + 6 * (u - 4) ^ 2 + 13 * (u - 4)) * (1 + ip X p.1 p.2) := by
    intro p _
    rw [rz17_D_split]
    ring
  rw [Finset.sum_congr rfl h]
  unfold mixedEnergy energy moment
  simp only [Finset.sum_add_distrib, Finset.sum_const, rz17_pairs_card, nsmul_eq_mul,
    ← Finset.mul_sum, pow_one]
  push_cast
  ring

/-- `W(q) = 0` on every edge of the bipyramid, read off from its moments. -/
theorem rz17_tbp_W : ∀ p ∈ pairs, rz17W (2 * (1 + ip tbp p.1 p.2)) = 0 := by
  have hval := FivePointMonotone.Solutions.Foundation.f1.tbpValid
  have hnn : ∀ p ∈ pairs, 0 ≤ rz17W (2 * (1 + ip tbp p.1 p.2)) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
    have := FivePointMonotone.Solutions.Foundation.f1.bounds tbp hval p.1 p.2 hne
    exact rz17_W_nonneg (by linarith [this.1])
  have hsum : ∑ p ∈ pairs, rz17W (2 * (1 + ip tbp p.1 p.2)) = 0 := by
    have hW : ∀ t : ℝ, rz17W (2 * (1 + t)) = 32 * (1 + t) ^ 5 - 96 * (1 + t) ^ 4 +
        104 * (1 + t) ^ 3 - 48 * (1 + t) ^ 2 + 8 * (1 + t) := by
      intro t
      unfold rz17W
      ring
    have key : ∑ p ∈ pairs, (32 * (1 + ip tbp p.1 p.2) ^ 5 - 96 * (1 + ip tbp p.1 p.2) ^ 4 +
        104 * (1 + ip tbp p.1 p.2) ^ 3 - 48 * (1 + ip tbp p.1 p.2) ^ 2 + 8 * (1 + ip tbp p.1 p.2)) =
        32 * moment 5 tbp - 96 * moment 4 tbp + 104 * moment 3 tbp - 48 * moment 2 tbp +
          8 * moment 1 tbp := by
      unfold moment
      simp only [pow_one, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    have m := FivePointMonotone.Solutions.Foundation.f1.momentT
    rw [Finset.sum_congr rfl fun p _ => hW _, key, m 1 (by norm_num), m 2 (by norm_num),
      m 3 (by norm_num), m 4 (by norm_num), m 5 (by norm_num)]
    norm_num
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum

/-- The energy comparison: for a valid configuration the rational-kernel energy exceeds that of the
bipyramid by at least `(K-energy difference) / W(u)`. -/
theorem rz17_compare (h2 : MomentBound 2) (h3 : MomentBound 3) {u : ℝ} (hu : 4 ≤ u) {X : Config}
    (hX : Valid X) :
    energy (rationalKernel u) tbp + (mixedEnergy X - mixedEnergy tbp) / rz17W u ≤
      energy (rationalKernel u) X := by
  have hW := rz17_W_pos hu
  have hval := FivePointMonotone.Solutions.Foundation.f1.tbpValid
  -- lower bound for `X`
  have hX' : ∑ p ∈ pairs, rz17D u (2 * (1 + ip X p.1 p.2)) / rz17W u ≤
      energy (rationalKernel u) X := by
    unfold energy
    refine Finset.sum_le_sum fun p hp => ?_
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
    exact (rz17_edge hu (FivePointMonotone.Solutions.Foundation.f1.bounds X hX p.1 p.2 hne)).1
  -- equality for the bipyramid
  have hT : energy (rationalKernel u) tbp =
      ∑ p ∈ pairs, rz17D u (2 * (1 + ip tbp p.1 p.2)) / rz17W u := by
    unfold energy
    refine Finset.sum_congr rfl fun p hp => ?_
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
    exact (rz17_edge hu (FivePointMonotone.Solutions.Foundation.f1.bounds tbp hval p.1 p.2 hne)).2
      (rz17_tbp_W p hp)
  rw [← Finset.sum_div] at hX' hT
  rw [rz17_sum] at hX' hT
  -- moment comparisons
  have hS := hX.1
  have h1 : moment 1 tbp ≤ moment 1 X := by
    rw [FivePointMonotone.Solutions.Foundation.f1.momentOne X hS,
      FivePointMonotone.Solutions.Foundation.f1.momentT 1 (by norm_num)]
    have : 0 ≤ dot (centroidSum X) (centroidSum X) := by
      unfold dot
      exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
    linarith
  have h2' := (h2 X hS).1
  have h3' := (h3 X hS).1
  have hx : 0 ≤ u - 4 := by linarith
  have c3 : 0 ≤ 8 * (u - 4) := by positivity
  have c2 : 0 ≤ 4 * ((u - 4) ^ 2 + 2 * (u - 4)) := by positivity
  have c1 : 0 ≤ 2 * ((u - 4) ^ 3 + 6 * (u - 4) ^ 2 + 13 * (u - 4)) := by positivity
  have d3 := mul_le_mul_of_nonneg_left h3' c3
  have d2 := mul_le_mul_of_nonneg_left h2' c2
  have d1 := mul_le_mul_of_nonneg_left h1 c1
  rw [hT, ← add_div]
  refine le_trans ?_ hX'
  rw [div_le_div_iff_of_pos_right hW]
  linarith

/-- RZ-17 from the second and third moment bounds. -/
theorem rz17_of_moments (h2 : MomentBound 2) (h3 : MomentBound 3) : RationalKernelMinimum := by
  intro u hu X
  have hW := rz17_W_pos hu
  have hval := FivePointMonotone.Solutions.Foundation.f1.tbpValid
  constructor
  · rintro ⟨hX, hmin⟩
    refine ⟨hX, ?_⟩
    have hle := hmin tbp hval
    have hcmp := rz17_compare h2 h3 hu hX
    obtain ⟨hK, hiff⟩ := f12 X hX.1
    have hq : (mixedEnergy X - mixedEnergy tbp) / rz17W u ≤ 0 := by linarith
    have hK' : mixedEnergy X - mixedEnergy tbp ≤ 0 := by
      by_contra hc
      have : 0 < (mixedEnergy X - mixedEnergy tbp) / rz17W u := div_pos (by linarith) hW
      linarith
    exact hiff.1 (by linarith)
  · rintro ⟨hX, hcong⟩
    refine ⟨hX, fun Y hY => ?_⟩
    rw [FivePointMonotone.Solutions.Foundation.f1.congruentEnergy _ X tbp hcong]
    have hcmp := rz17_compare h2 h3 hu hY
    have hK := (f12 Y hY.1).1
    have : 0 ≤ (mixedEnergy Y - mixedEnergy tbp) / rz17W u := div_nonneg (by linarith) hW.le
    linarith

/-- RZ-17, assuming the moment bounds of F-3 (the registered conditional form). -/
theorem rz17_of (h3 : LowMomentBounds) : RationalKernelMinimum :=
  rz17_of_moments h3.second h3.third

set_option maxRecDepth 100000 in
/-- RZ-17.  The second and third moment bounds are assembled from the F-3 certificate rows exactly as
in `f3`, without the fourth-moment rows. -/
theorem rz17 : RationalKernelMinimum :=
  rz17_of_moments
    (LowGram.bound2
      ⟨LowGram.nf2_14_spec, LowGram.nf2_15_spec, LowGram.nf2_16_spec, LowGram.nf2_17_spec,
       LowGram.nf2_18_spec, LowGram.nf2_19_spec, LowGram.nf2_20_spec, LowGram.nf2_21_spec,
       LowGram.nf2_22_spec, LowGram.nf2_23_spec, LowGram.nf2_24_spec, LowGram.nf2_25_spec⟩)
    (LowGram.bound3
      ⟨LowGram.nf3_3_spec, LowGram.nf3_7_spec, LowGram.nf3_8_spec, LowGram.nf3_9_spec,
       LowGram.nf3_11_spec, LowGram.nf3_12_spec, LowGram.nf3_15_spec, LowGram.nf3_17_spec,
       LowGram.nf3_20_spec, LowGram.nf3_21_spec, LowGram.nf3_22_spec, LowGram.nf3_23_spec,
       LowGram.nf3_24_spec, LowGram.nf3_25_spec⟩)

end

end FivePointMonotone.Solutions.Riesz

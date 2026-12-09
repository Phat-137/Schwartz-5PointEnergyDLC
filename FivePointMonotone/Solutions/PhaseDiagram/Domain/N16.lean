import FivePointMonotone.Solutions.PhaseDiagram.Domain.N16.Locate
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N16.Certificate
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N16.Sum

/-!
# PD-N16. Area of the soft deletion at the original endpoint

We work directly on the ordered triangle. The small-mean comparison
and eighteen quadratic bounds exclude b ≤ 0.350400. The thin remaining
tip up to 0.350405 contributes only to the upper bound. Beyond it,
forty-eight consecutive pairs of trapezoids bracket the deletion set.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone.PhaseDiagram.Domain Set MeasureTheory

namespace N16

private noncomputable def tip := polygon ⟨3504000,3504050⟩ ⟨0,0⟩ ⟨660000,660000⟩

private lemma tip_area : volume tip = area 66000000 :=
  polygon_area (v := ⟨3504000,3504050⟩) (u := ⟨0,0⟩) (w := ⟨660000,660000⟩)
    (by decide) (by decide)

private lemma cover {s : ℝ} {L : ℝ → ℝ} (hs : Depth s)
    (hL : softDiagonalProfile L) (hl : Exponent (L s)) :
    softDeletion L s ⊆ tip ∪ portion (softDeletion L s) 3504050 5000000 := by
  intro p hp
  have hb := locate hs hL hl hp
  rcases le_or_gt p.2 (coord 3504050) with h | h
  · left
    have ha : p.1 ≤ coord 660000 := by
      by_contra! h'
      have hmul := mul_le_mul h'.le hb.le (coord_nn _) hp.1.1
      have hs₀ : 0 ≤ s := by linarith only [hs.1]
      have hs₁ : s ≤ 151/1000 := by linarith only [hs.2]
      have hz : p.1*p.2 < s^2 := hp.2.1
      norm_num [coord] at hmul
      linarith only [hmul,hz,pow_le_pow_left₀ hs₀ hs₁ 2]
    refine ⟨⟨hb,h⟩,?_,?_⟩
    · simpa [line,coord] using hp.1.1
    · simpa [line] using ha
  · right
    refine ⟨hp,h,?_⟩
    have hb' : p.2 ≤ 1/2 := hp.1.2.2
    norm_num [coord]
    linarith only [hb']

end N16

open N16 in
theorem n16 : n16Spec := by
  intro s l L hsq hL
  have hs : Depth s := hsq.1
  have hl := bracket hs hL
  obtain ⟨h₁,h₂⟩ := sum_bounds hs hl consecutive validated
  rw [lower_count] at h₁
  rw [upper_count] at h₂
  constructor
  · refine le_trans ?_ (lower_bound h₁)
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · refine (measure_mono (cover hs hL hl)).trans ((measure_union_le _ _).trans ?_)
    rw [tip_area]
    refine (add_le_add le_rfl h₂).trans ?_
    rw [← area_add]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end FivePointMonotone.Solutions.PhaseDiagram.Domain

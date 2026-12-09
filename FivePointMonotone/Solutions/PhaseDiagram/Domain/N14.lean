import FivePointMonotone.Solutions.PhaseDiagram.Domain.N14.Near
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N14.Range
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N14.Head
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N14.Tail

/-!
# PD-N14. Finite supporting signs for the soft potential at the original endpoint

The local comparison excludes b < 1/5. Twenty one-dimensional intervals
then suffice to confine the equal-energy curve to a small rectangle and
prove ab < 0.015. Gaussian multiples of the equal-energy identity control
the first 24 signs there. Higher orders split at a = 0.019.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone.PhaseDiagram.Domain Set

theorem n14 : n14Spec := by
  intro s l L hs hL hr p hp ha hb hz he
  have hl := N14.bracket hs.1 hL
  have h : s ∈ Ioc (0:ℝ) (158/1000) := by
    constructor <;> linarith only [hs.1.1,hs.1.2]
  have hb' := N14.near hs.1 hl hr (hL.2 s h).2.1 hp ha hb hz he
  obtain ⟨hA,hB,hZ⟩ := N14.locate hs.1 hl hp ha hb' he
  have hβ := N14.beta_pos hs.1 hl hA hB he
  refine ⟨hβ,hZ,?_⟩
  intro n hn hn'
  rcases le_or_gt n 24 with h₁ | h₁
  · exact N14.head hs.1 hl hA hB he hn h₁
  dsimp only
  rw [ite_eq_right (by omega : ¬ (5 ≤ n ∧ n ≤ 9))]
  exact N14.tail hs.1 hA hB hZ hβ h₁ hn'

end FivePointMonotone.Solutions.PhaseDiagram.Domain

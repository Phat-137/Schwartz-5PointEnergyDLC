import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.SignsLocal
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.SignsMoment
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Exterior

/-!
# Coefficient signs on the endpoint chart

The local coefficient tail starts at order 24. Four choices for the
ends of the negative coefficient block cover the chart. The exterior
moment tail starts at order 8, with its seventh coefficient checked
separately. All numerical conditions use rational interval operations.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open FivePointMonotone.PhaseDiagram.Domain Fixed

/-- Finite coefficient checks, infinite tails and exterior continuation. -/
def tipSigns (R D Q : Box) : Bool :=
  (localCheck R D Q 24 6 11 || localCheck R D Q 24 6 10 ||
    localCheck R D Q 24 7 12 || localCheck R D Q 24 6 12) &&
  momentCheck R D Q 8 && exteriorCheck R D Q

noncomputable section

lemma tipSigns_sound {r d q l : ℝ} {R D Q : Box}
    (hr : Holds R r) (hd : Holds D d) (hq : Holds Q q) (hdpos : 0 < d)
    (hkl : 0 < deriv (fun t => kernel t (r*d,1/2-d)) l)
    (hbeta : boundaryBeta (r*d,1/2-d) l = q*d)
    (hc : tipSigns R D Q = true) :
    LocalArcSigns (r*d,1/2-d) l ∧ ExteriorArcSigns (r*d,1/2-d) l := by
  simp only [tipSigns, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨hloc,hmom⟩,hext⟩ := hc
  have hl : LocalArcSigns (r*d,1/2-d) l := by
    rcases hloc with ((h | h) | h) | h <;>
      exact localCheck_sound hr hd hq hdpos hkl hbeta h
  refine ⟨hl,?_⟩
  unfold ExteriorArcSigns
  rw [hbeta]
  dsimp only
  intro a haa hab _ _
  constructor
  · intro n hn hB
    exact exteriorCheck_sound hr hd hq hdpos hext haa hB n hn
  · intro hneg n hn
    have ha : (r+q/2)*d ≤ a := by nlinarith only [hneg]
    have ha' : a ≤ 1/2 := by linarith only [hab,hdpos]
    exact momentCheck_sound hr hd hq hdpos hmom ha ha' n hn

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07

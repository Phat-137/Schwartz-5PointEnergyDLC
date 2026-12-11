import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.System

/-! # One Newton refinement of the root coordinates -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open Fixed
open Arc (Cell real pt span hold_pt hold_span Inside)
noncomputable section

def RBox (c : Cell) : Box := pt c.a + evaluator.moveA c (span 0 c.d)
def LBox (c : Cell) : Box := pt c.l + evaluator.moveL c (span 0 c.d)

theorem hold_refined {c : Cell} {r d l : ℝ} (hc : evaluator.core c = true)
    (hi : Inside (real c.a) (real c.b) (real c.l)
      (real c.u) (real c.d) (real c.v) r d l)
    (hz : Root.ZeroAt system r d l) :
    Holds (RBox c) r ∧ Holds (LBox c) l := by
  have hv := evaluator.core_sound hc
  obtain ⟨ha,hb,hl,ga,gb,gl,hs,hH,hG⟩ := Root.secants system hv.center hi
  have hD : Holds (span 0 c.d) (d-real c.b) :=
    hold_span (by simpa only [real, Int.cast_zero, zero_div, sub_zero] using hi.snd)
  obtain ⟨hR,hL⟩ := evaluator.moves hs hi.fst hD hi.last
  rw [hz.1,zero_sub] at hH
  rw [hz.2,zero_sub] at hG
  have eR : real c.a +
      Root.stepA system (real c.a) (real c.b) (real c.l) (real c.p) (real c.q)
        ha hb hl ga gb gl (r-real c.a) (d-real c.b) (l-real c.l) = r := by
    unfold Root.stepA
    linear_combination (real c.p)*hH + (real c.q)*hG
  have eL : real c.l +
      Root.stepL system (real c.a) (real c.b) (real c.l) (real c.r) (real c.t)
        ha hb hl ga gb gl (r-real c.a) (d-real c.b) (l-real c.l) = l := by
    unfold Root.stepL
    linear_combination (real c.r)*hH + (real c.t)*hG
  exact ⟨eR ▸ (hold_pt c.a).add hR, eL ▸ (hold_pt c.l).add hL⟩

end
end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07

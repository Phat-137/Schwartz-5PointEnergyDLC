import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Facts
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Refine
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Signs
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Coordinates

/-! # The numerical test supplies all physical properties of each root -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
open FivePointMonotone.PhaseDiagram.Domain Fixed

noncomputable def test (c : Arc.Cell) : Bool :=
  Eval.broad (RBox c) c.Y (LBox c) &&
    tipSigns (RBox c) c.Y (Eval.QBox (RBox c) c.Y (LBox c))

theorem test_sound : Root.Sound evaluator Good test := by
  intro c hcore hc r d l hi hz
  obtain ⟨hb,hs⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hr,hl⟩ := hold_refined hcore hi hz
  have hd := Arc.hold_span hi.snd
  obtain ⟨hp,hfacts⟩ := Eval.broad_facts hr hd hl hb
  refine ⟨hp,fun hdpos => ?_⟩
  obtain ⟨hgeo,hkl,hq⟩ := hfacts hdpos
  have hroot := root_of_zero hp hgeo.2.1.ne hz.1 hz.2
  have hbeta : boundaryBeta (r*d,1/2-d) l =
      (boundaryBeta (r*d,1/2-d) l / d)*d := (div_mul_cancel₀ _ hdpos.ne').symm
  exact ⟨hgeo,hroot,tipSigns_sound hr hd hq hdpos hkl hbeta hs⟩

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07

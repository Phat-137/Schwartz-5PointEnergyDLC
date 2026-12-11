import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Eval
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Boxes

/-! # The normalized equations as a certified interval system -/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain.N07

noncomputable def system : Root.System where
  H := H
  G := G
  Ha := Hr
  Hb := Hd
  Hl := Hl
  Ga := Gr
  Gb := Gd
  Gl := Gl
  hc := continuous_H
  gc := continuous_G
  der_Ha := der_Hr
  der_Hb := der_Hd
  der_Hl := der_Hl
  der_Ga := der_Gr
  der_Gb := der_Gd
  der_Gl := der_Gl

def evaluator : Root.Evaluator system where
  HBox := Eval.HBox
  GBox := Eval.GBox
  HaBox := Eval.HrBox
  HbBox := Eval.HdBox
  HlBox := Eval.HlBox
  GaBox := Eval.GrBox
  GbBox := Eval.GdBox
  GlBox := Eval.GlBox
  hold_H := Eval.hold_H
  hold_G := Eval.hold_G
  hold_Ha := Eval.hold_Hr
  hold_Hb := Eval.hold_Hd
  hold_Hl := Eval.hold_Hl
  hold_Ga := Eval.hold_Gr
  hold_Gb := Eval.hold_Gd
  hold_Gl := Eval.hold_Gl

end FivePointMonotone.Solutions.PhaseDiagram.Domain.N07

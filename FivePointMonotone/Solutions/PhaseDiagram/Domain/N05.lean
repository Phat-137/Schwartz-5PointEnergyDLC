import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Join
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Signs
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N05.Charts

/-!
# PD-N05. The middle arc of exact boundary roots

The chart proof supplies a single continuous pair of root functions,
strict increase of the exponent, and both coefficient sign conditions.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone.PhaseDiagram.Domain Arc

private theorem N05.sound : Sound N05.test := by
  intro c hc a b l ha hb _ hq hkl _
  exact middleSigns_sound ha hb hq hkl hc

theorem n05 : n05Spec := by
  intro s _ _
  simpa only [show real 18000000000000000000000000 = 18/100 by norm_num [real, Fixed.S],
    show real 32000000000000000000000000 = 32/100 by norm_num [real, Fixed.S]] using
    certified N05.sound N05.verified s

end FivePointMonotone.Solutions.PhaseDiagram.Domain

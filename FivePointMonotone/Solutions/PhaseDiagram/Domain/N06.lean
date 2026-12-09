import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Join
import FivePointMonotone.Solutions.PhaseDiagram.Domain.Arc.Signs
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N06.Charts

/-!
# PD-N06. Upper boundary arc, 0.32 ≤ b ≤ 0.35

The 123 charts cover the closed interval, including each joining point.
The exterior test continues with positive shifted moments when the
linearly varying multiplier becomes negative.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone.PhaseDiagram.Domain Arc

private theorem upper_sound : Sound N06.test := by
  intro c hc a b l ha hb _ hq hk _
  exact upperSigns_sound ha hb hq hk hc

theorem n06 : n06Spec := by
  intro s l _
  have h := certified upper_sound N06.verified s
  rw [show real 32000000000000000000000000 = 32/100 by norm_num [real,Fixed.S],
      show real 35000000000000000000000000 = 35/100 by norm_num [real,Fixed.S]] at h
  exact h

end FivePointMonotone.Solutions.PhaseDiagram.Domain

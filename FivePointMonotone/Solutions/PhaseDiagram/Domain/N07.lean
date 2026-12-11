import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07.Charts

/-!
# PD-N07. Boundary arc at the triangular bipyramid

The ratio a/(1/2-b) and the exponent extend continuously to b=1/2.
The checked normalized charts supply the exact roots, strict exponent
monotonicity, all-order coefficient signs, and exterior continuation.
-/

namespace FivePointMonotone.Solutions.PhaseDiagram.Domain
open FivePointMonotone.PhaseDiagram.Domain

theorem n07 : n07Spec := by
  intro s l _
  obtain ⟨R,L,hR,hL,hm,hg⟩ := N07.Root.certified N07.test_sound N07.Charts.verified
  rw [show Arc.real 0 = 0 by norm_num [Arc.real,Fixed.S],
    show Arc.real 15000000000000000000000000 = 3/20 by norm_num [Arc.real,Fixed.S]]
    at hR hL hm hg
  exact N07.physical_arc hR hL hm hg s

end FivePointMonotone.Solutions.PhaseDiagram.Domain

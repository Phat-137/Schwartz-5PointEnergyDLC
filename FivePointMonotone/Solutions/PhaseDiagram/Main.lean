import FivePointMonotone.Solutions.Main.M2
import FivePointMonotone.Solutions.PhaseDiagram.Assembly

namespace FivePointMonotone.Solutions.PhaseDiagram

/-- The finite number of phases, arbitrary coexistence, joint realization and local coordinates. -/
theorem arbitraryFinitePhases : FivePointMonotone.PhaseDiagram.Phases.MainResult :=
  arbitraryFinitePhasesOf FivePointMonotone.Solutions.Main.m2

/-- The exact set of ordered realizable parameters and its boundary and rigidity properties. -/
theorem exactRealizableDomain : FivePointMonotone.PhaseDiagram.Domain.ExactRealizableDomain :=
  Domain.exactRealizableDomainOf FivePointMonotone.Solutions.Main.m2

end FivePointMonotone.Solutions.PhaseDiagram

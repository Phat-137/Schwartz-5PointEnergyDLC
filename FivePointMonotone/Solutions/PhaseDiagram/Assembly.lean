import FivePointMonotone.Solutions.PhaseDiagram.N.N01
import FivePointMonotone.Solutions.PhaseDiagram.N.N02
import FivePointMonotone.Solutions.PhaseDiagram.N.N03
import FivePointMonotone.Solutions.PhaseDiagram.N.N04
import FivePointMonotone.Solutions.PhaseDiagram.N.N05
import FivePointMonotone.Solutions.PhaseDiagram.N.N06
import FivePointMonotone.Solutions.PhaseDiagram.N.N07
import FivePointMonotone.Solutions.PhaseDiagram.N.N08
import FivePointMonotone.Solutions.PhaseDiagram.N.N09
import FivePointMonotone.Solutions.PhaseDiagram.N.N10
import FivePointMonotone.Solutions.PhaseDiagram.N.N11
import FivePointMonotone.Solutions.PhaseDiagram.N.N12
import FivePointMonotone.Solutions.PhaseDiagram.N.N13
import FivePointMonotone.Solutions.PhaseDiagram.N.N14
import FivePointMonotone.Solutions.PhaseDiagram.N.N13T
import FivePointMonotone.Solutions.PhaseDiagram.N.NA
import FivePointMonotone.Solutions.PhaseDiagram.Domain.A01
import FivePointMonotone.Solutions.PhaseDiagram.Domain.A02
import FivePointMonotone.Solutions.PhaseDiagram.Domain.A03
import FivePointMonotone.Solutions.PhaseDiagram.Domain.A04
import FivePointMonotone.Solutions.PhaseDiagram.Domain.A05
import FivePointMonotone.Solutions.PhaseDiagram.Domain.A06
import FivePointMonotone.Solutions.PhaseDiagram.Domain.A07
import FivePointMonotone.Solutions.PhaseDiagram.Domain.A08
import FivePointMonotone.Solutions.PhaseDiagram.Domain.A09
import FivePointMonotone.Solutions.PhaseDiagram.Domain.A10
import FivePointMonotone.Solutions.PhaseDiagram.Domain.A11
import FivePointMonotone.Solutions.PhaseDiagram.Domain.A12
import FivePointMonotone.Solutions.PhaseDiagram.Domain.A13
import FivePointMonotone.Solutions.PhaseDiagram.Domain.A14
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N01
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N02
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N03
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N04
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N05
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N06
import FivePointMonotone.Solutions.PhaseDiagram.Domain.N07
import FivePointMonotone.Solutions.Foundation.F1

namespace FivePointMonotone.Solutions.PhaseDiagram

/-- Compose the accepted finite-phase results using the spherical classification. -/
theorem arbitraryFinitePhasesOf (classification : FivePointMonotone.Main.PositiveHalfLineClassification) :
    FivePointMonotone.PhaseDiagram.Phases.MainResult :=
  N.na classification N.n01 N.n02 N.n03 N.n04 N.n05 N.n06 N.n07 N.n08 N.n09 N.n10 N.n11
    N.n12 N.n13t N.n13 N.n14

namespace Domain

open FivePointMonotone.PhaseDiagram.Domain

/-- Compose the accepted analytic and numerical results for the exact domain. -/
theorem exactRealizableDomainOf (classification : FivePointMonotone.Main.PositiveHalfLineClassification) :
    ExactRealizableDomain := by
  have reduction := (a01 classification FivePointMonotone.Solutions.Foundation.f1 N.n01).1
  have supports := a07 a04.1 a06.1 n01 n03
  obtain ⟨shape, soft⟩ := a09 a04.2
  have radial := a11 shape soft
  have diagonalStrip : ∀ t m, diagonalCritical t m → DiagonalStripSupport t m :=
    fun t m hm => (supports.2 t m hm).2
  have boundary := a10 a04.1 a06.1 a05.1 soft diagonalStrip n04 n05 n06 n07
  obtain ⟨⟨s, l⟩, squareRoot, _⟩ := n01.1
  obtain ⟨⟨t, m⟩, diagonalRoot, _⟩ := n03.1
  obtain ⟨A, L, lT, curve, separation⟩ := boundary t m diagonalRoot
  obtain ⟨large, shallow⟩ := a08 a02 a03.1 a05.1 a05.2 n02 supports s l t m
    squareRoot diagonalRoot
  obtain ⟨_, exclusion, witnesses⟩ := a13 reduction a02 a03.1 a03.2 soft radial a12.1 n01.2
    s l t m A L lT squareRoot diagonalRoot curve separation large shallow
  exact ⟨s, l, t, m, A, L, lT,
    a14 reduction n01.1 n03.1 s l t m A L lT squareRoot diagonalRoot curve separation
      large exclusion witnesses soft radial⟩

end Domain

end FivePointMonotone.Solutions.PhaseDiagram

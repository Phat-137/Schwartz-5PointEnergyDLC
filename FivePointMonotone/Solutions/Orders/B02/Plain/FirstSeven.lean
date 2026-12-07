import FivePointMonotone.Solutions.Orders.B02.Plain.Batch01
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch02
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch03
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch04
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch05
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch06
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch07

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

noncomputable def firstPackets : List (Array Witness) :=
  [batch01Witnesses, batch02Witnesses, batch03Witnesses, batch04Witnesses,
   batch05Witnesses, batch06Witnesses, batch07Witnesses]

/-- Every three-factor witness without geometric rows in packets 01–07 has a positive residual. -/
theorem firstSeven : ∀ ws ∈ firstPackets, ∀ w ∈ selected ws, PositiveResidual w := by
  simp only [firstPackets, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨part01.2.2, part02.2.2, part03.2.2, part04.2.2, part05.2.2, part06.2.2, part07.2.2⟩

theorem firstSevenCounts : (firstPackets.map fun ws => (selected ws).length).sum = 234 ∧
    (firstPackets.map fun ws => ((selected ws).map fun w => w.claims.size).sum).sum = 3218 := by
  simp only [firstPackets, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    part01.1, part02.1, part03.1, part04.1, part05.1, part06.1, part07.1,
    part01.2.1, part02.2.1, part03.2.1, part04.2.1, part05.2.1, part06.2.1, part07.2.1]
  decide

/-- The second half of the fixed packets. -/
noncomputable def laterPackets : List (Array Witness) :=
  [batch08Witnesses, batch09Witnesses, batch10Witnesses, batch11Witnesses,
   batch12Witnesses, batch13Witnesses, batch14Witnesses]

/-- Combining the two packet groups leaves only the three-factor witnesses with geometric rows. -/
theorem three_residuals_iff_geometry
    (later : ∀ ws ∈ laterPackets, ∀ w ∈ selected ws, PositiveResidual w) :
    (∀ ws ∈ firstPackets ++ laterPackets, ∀ w ∈ (ws : Array Witness).toList,
      w.model.three = true → PositiveResidual w) ↔
    (∀ ws ∈ firstPackets ++ laterPackets, ∀ w ∈ (ws : Array Witness).toList,
      w.model.three = true → w.model.geometry = true → PositiveResidual w) := by
  refine ⟨fun h ws hws w hw hthree _ => h ws hws w hw hthree, ?_⟩
  intro geometry ws hws w hw hthree
  cases hgeometry : w.model.geometry with
  | false =>
    have selectedWitness : w ∈ selected ws := List.mem_filter.mpr ⟨hw, by simp [hthree, hgeometry]⟩
    rcases List.mem_append.mp hws with hfirst | hlater
    · exact firstSeven ws hfirst w selectedWitness
    · exact later ws hlater w selectedWitness
  | true => exact geometry ws hws w hw hthree hgeometry

end FivePointMonotone.Solutions.Orders.Batches.Fast

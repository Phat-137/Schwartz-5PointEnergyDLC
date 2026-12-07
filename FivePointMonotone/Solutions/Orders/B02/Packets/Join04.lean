import FivePointMonotone.Solutions.Orders.B02.Packet
import FivePointMonotone.Solutions.Orders.B02.Plain.Batch04
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Free04
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed04
import FivePointMonotone.Solutions.Orders.B02.Reinforced.Example04

namespace FivePointMonotone.Solutions.Orders.Batches
open OrderCertificate
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option Elab.async false

namespace Reinforced

/-- The third strengthened witness is the already checked example at array
index four. Keep the original order on either side of it. -/
noncomputable def rest04 : List Witness :=
  (selected batch04Witnesses).take 2 ++ (selected batch04Witnesses).drop 3

def Residuals04 : Prop := ∀ w ∈ rest04, PositiveResidual w

theorem counts04 : rest04.length = 21 ∧ (rest04.map fun w => w.claims.size).sum = 21 := by
  decide +kernel

theorem split04 : (∀ w ∈ selected batch04Witnesses, PositiveResidual w) ↔ Residuals04 := by
  let xs := selected batch04Witnesses
  have e : xs = xs.take 2 ++ batch04Witnesses[4]! :: xs.drop 3 := rfl
  change (∀ w ∈ xs, PositiveResidual w) ↔ ∀ w ∈ xs.take 2 ++ xs.drop 3, PositiveResidual w
  conv => lhs; rw [e]
  simp only [List.forall_mem_append, List.forall_mem_cons, strengthened04, true_and]

theorem part04_iff : Part batch04Witnesses 22 ↔ Residuals04 := by
  rw [← split04]
  refine ⟨fun h w hw => (h.2 w hw).2,fun h => ⟨by decide +kernel,?_⟩⟩
  have sizes : (selected batch04Witnesses).all (fun w => w.claims.size == 1) = true := by
    decide +kernel
  exact fun w hw => ⟨eq_of_beq (List.all_eq_true.mp sizes w hw),h w hw⟩

end Reinforced

theorem Packets.join04 (h : Reinforced.Residuals04) : Packets.Part batch04Witnesses 115 304 :=
  Packets.join Fast.part04 Ordinary.free04 Ordinary.fixed04 (Reinforced.part04_iff.mpr h)
    (by decide +kernel) (by decide +kernel)

end FivePointMonotone.Solutions.Orders.Batches

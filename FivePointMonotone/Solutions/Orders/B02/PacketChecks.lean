import FivePointMonotone.Solutions.Orders.B02.OrdinaryChecks
import FivePointMonotone.Solutions.Orders.B02.Packets.Batch01
import FivePointMonotone.Solutions.Orders.B02.Packets.Batch02
import FivePointMonotone.Solutions.Orders.B02.Packets.Batch03
import FivePointMonotone.Solutions.Orders.B02.Packets.Join04
import FivePointMonotone.Solutions.Orders.B02.Packets.Batch05
import FivePointMonotone.Solutions.Orders.B02.Packets.Batch06
import FivePointMonotone.Solutions.Orders.B02.Packets.Batch07
import FivePointMonotone.Solutions.Orders.B02.Packets.Batch08
import FivePointMonotone.Solutions.Orders.B02.Packets.Batch09
import FivePointMonotone.Solutions.Orders.B02.Packets.Batch10
import FivePointMonotone.Solutions.Orders.B02.Packets.Batch11
import FivePointMonotone.Solutions.Orders.B02.Packets.Batch12
import FivePointMonotone.Solutions.Orders.B02.Packets.Batch13
import FivePointMonotone.Solutions.Orders.B02.Packets.Batch14

namespace FivePointMonotone.Solutions.Orders.Batches
open OrderCertificate

open Reinforced in
/-- Assemble by model instead. Only the strengthened witnesses are
needed after the reduction for all other rows. -/
theorem Reinforced.by_model (rest : Reinforced.Residuals04) : Ordinary.Strengthened := by
  simp only [Ordinary.Strengthened,batchParts,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true]
  exact ⟨passes part01, passes part02, passes part03, passes (part04_iff.mpr rest),
      passes part05, passes part06, passes part07, passes part08,
      passes part09, passes part10, passes part11, passes part12, passes part13, passes part14⟩

end FivePointMonotone.Solutions.Orders.Batches

namespace FivePointMonotone.Solutions.Orders.Batches.Packets
open OrderCertificate

/-- Assemble by original packet. The fourth packet is split at its
previously checked strengthened example. -/
theorem of_rest04 (rest : Reinforced.Residuals04) : ThreeFactorResiduals := by
  have batch04 := join04 rest
  simp only [ThreeFactorResiduals,batchParts,List.forall_mem_cons,List.not_mem_nil,
    false_implies,implies_true,and_true]
  exact ⟨batch01.2.2, batch02.2.2, batch03.2.2, batch04.2.2,
    batch05.2.2, batch06.2.2, batch07.2.2, batch08.2.2,
    batch09.2.2, batch10.2.2, batch11.2.2, batch12.2.2,
    batch13.2.2, batch14.2.2⟩

theorem iff_rest04 : ThreeFactorResiduals ↔ Reinforced.Residuals04 := by
  refine ⟨?_,of_rest04⟩
  intro h
  apply Reinforced.split04.mp
  intro w hw
  obtain ⟨mem,flag⟩ := List.mem_filter.mp hw
  have hs : batch04Witnesses ∈ batchParts := by
    simp only [batchParts,List.mem_cons,true_or,or_true]
  exact h batch04Witnesses hs w mem (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp flag).1).1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem sizes04 :
    (batch04Witnesses.toList.filter fun w => w.model.three).length = 115 ∧
    ((batch04Witnesses.toList.filter fun w => w.model.three).map fun w => w.claims.size).sum = 304 := by
  decide +kernel

theorem totals :
    (batchParts.map fun ws => (ws.toList.filter fun w => w.model.three).length).sum = 1612 ∧
    (batchParts.map fun ws => ((ws.toList.filter fun w => w.model.three).map
      fun w => w.claims.size).sum).sum = 9948 := by
  simp only [batchParts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    batch01.1, batch01.2.1, batch02.1, batch02.2.1,
    batch03.1, batch03.2.1, sizes04.1, sizes04.2,
    batch05.1, batch05.2.1, batch06.1, batch06.2.1,
    batch07.1, batch07.2.1, batch08.1, batch08.2.1,
    batch09.1, batch09.2.1, batch10.1, batch10.2.1,
    batch11.1, batch11.2.1, batch12.1, batch12.2.1,
    batch13.1, batch13.2.1, batch14.1, batch14.2.1]
  decide

end FivePointMonotone.Solutions.Orders.Batches.Packets

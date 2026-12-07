import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed01
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed02
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed03
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed04
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed05
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed06
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed07
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed08
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed09
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed10
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed11
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed12
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed13
import FivePointMonotone.Solutions.Orders.B02.Ordinary.Fixed14
import FivePointMonotone.Solutions.Orders.B02.Guards

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

theorem fixedCounts : (batchParts.map fun ws => (selected true ws).length).sum = 806 ∧
    (batchParts.map fun ws => ((selected true ws).map fun w => w.claims.size).sum).sum = 806 := by
  simp only [batchParts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    fixed01.1,fixed01.2.1,
    fixed02.1,fixed02.2.1,
    fixed03.1,fixed03.2.1,
    fixed04.1,fixed04.2.1,
    fixed05.1,fixed05.2.1,
    fixed06.1,fixed06.2.1,
    fixed07.1,fixed07.2.1,
    fixed08.1,fixed08.2.1,
    fixed09.1,fixed09.2.1,
    fixed10.1,fixed10.2.1,
    fixed11.1,fixed11.2.1,
    fixed12.1,fixed12.2.1,
    fixed13.1,fixed13.2.1,
    fixed14.1,fixed14.2.1]
  decide

theorem fixedComplete : ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, w.model.three = true →
    w.model.geometry = true → w.model.strong = none → w.model.fixed.isSome = true →
    PositiveResidual w := by
  simp only [batchParts,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨passes fixed01,
    passes fixed02,
    passes fixed03,
    passes fixed04,
    passes fixed05,
    passes fixed06,
    passes fixed07,
    passes fixed08,
    passes fixed09,
    passes fixed10,
    passes fixed11,
    passes fixed12,
    passes fixed13,
    passes fixed14⟩

theorem fixedAccepted : ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, w.model.three = true →
    w.model.geometry = true → w.model.strong = none → w.model.fixed.isSome = true →
    approvedModel w.model = true ∧ checkWitness w = true := by
  intro ws hs w hw ht hg hq ho
  exact accept_of_residual hs hw (fixedComplete ws hs w hw ht hg hq ho)

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

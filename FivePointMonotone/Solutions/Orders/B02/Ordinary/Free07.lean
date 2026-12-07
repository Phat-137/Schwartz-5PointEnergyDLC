import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case free07_0 from batch07Witnesses 0 bits 93 axes [4150] claims 106 cuts [32, 68, 109, 142, 151, 164, 172, 184, 200, 212, 214, 348] universal

private lemma exactList07 : selected false batch07Witnesses = [
    batch07Witnesses[0]!] := by rfl

theorem free07_onCuts : ∀ w ∈ selected false batch07Witnesses, Endpoints.OnCuts w := by
  rw [exactList07]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact free07_0_onCuts

theorem free07 : Part false batch07Witnesses 1 106 := by
  unfold Part
  rw [exactList07]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact free07_0

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

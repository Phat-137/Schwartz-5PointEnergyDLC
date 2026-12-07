import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case free05_0 from batch05Witnesses 0 bits 96 axes [0] claims 551 cuts [47, 104, 154, 178, 197, 220, 240, 261, 271, 292, 306, 483] universal
geometric_case free05_2 from batch05Witnesses 2 bits 139 axes [1740] claims 12 cuts [84, 154, 197, 241, 243, 420] universal

private lemma exactList05 : selected false batch05Witnesses = [
    batch05Witnesses[0]!, batch05Witnesses[2]!] := by rfl

theorem free05_onCuts : ∀ w ∈ selected false batch05Witnesses, Endpoints.OnCuts w := by
  rw [exactList05]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free05_0_onCuts, free05_2_onCuts⟩

theorem free05 : Part false batch05Witnesses 2 563 := by
  unfold Part
  rw [exactList05]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free05_0, free05_2⟩

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

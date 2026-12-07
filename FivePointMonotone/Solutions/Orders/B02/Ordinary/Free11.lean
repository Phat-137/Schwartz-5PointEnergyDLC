import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case free11_0 from batch11Witnesses 0 bits 138 axes [2659] claims 152 cuts [49, 98, 157, 182, 209, 232, 256, 276, 296, 298, 486] universal
geometric_case free11_1 from batch11Witnesses 1 bits 109 axes [2469] claims 63 cuts [69, 125, 162, 198, 230, 371] universal

private lemma exactList11 : selected false batch11Witnesses = [
    batch11Witnesses[0]!, batch11Witnesses[1]!] := by rfl

theorem free11_onCuts : ∀ w ∈ selected false batch11Witnesses, Endpoints.OnCuts w := by
  rw [exactList11]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free11_0_onCuts, free11_1_onCuts⟩

theorem free11 : Part false batch11Witnesses 2 215 := by
  unfold Part
  rw [exactList11]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free11_0, free11_1⟩

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

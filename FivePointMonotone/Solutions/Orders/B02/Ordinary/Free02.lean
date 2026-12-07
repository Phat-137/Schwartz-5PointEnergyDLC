import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case free02_0 from batch02Witnesses 0 bits 130
    axes [230, 680, 21, 900, 1130, 62, 74, 87, 90, 101, 110, 121, 130, 140, 150, 160, 170, 180, 190, 3480, 211, 220]
    claims 192 cuts [33, 67, 103, 141, 178, 190, 204, 224, 236, 249, 267, 276, 288, 298, 300, 468] interior
geometric_case free02_2 from batch02Witnesses 2 bits 68 axes [2650] claims 44 cuts [59, 95, 119, 138, 157, 265] universal

private lemma exactList02 : selected false batch02Witnesses = [
    batch02Witnesses[0]!, batch02Witnesses[2]!] := by rfl

theorem free02_onCuts : ∀ w ∈ selected false batch02Witnesses, Endpoints.OnCuts w := by
  rw [exactList02]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free02_0_onCuts, free02_2_onCuts⟩

theorem free02 : Part false batch02Witnesses 2 236 := by
  unfold Part
  rw [exactList02]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free02_0, free02_2⟩

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

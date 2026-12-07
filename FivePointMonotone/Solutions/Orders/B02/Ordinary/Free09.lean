import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case free09_0 from batch09Witnesses 0 bits 122 axes [3230] claims 402 cuts [39, 85, 128, 167, 184, 208, 228, 240, 261, 278, 280, 430] universal
geometric_case free09_1 from batch09Witnesses 1 bits 100
    axes [170, 500, 21, 660, 51, 62, 1150, 80, 90, 100, 110, 120, 130, 2160, 150, 160]
    claims 402 cuts [53, 109, 149, 172, 206, 230, 259, 262, 402] interior
geometric_case free09_2 from batch09Witnesses 2 bits 102 axes [2650] claims 24 cuts [51, 112, 134, 159, 180, 202, 210, 331] universal

private lemma exactList09 : selected false batch09Witnesses = [
    batch09Witnesses[0]!, batch09Witnesses[1]!, batch09Witnesses[2]!] := by rfl

theorem free09_onCuts : ∀ w ∈ selected false batch09Witnesses, Endpoints.OnCuts w := by
  rw [exactList09]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free09_0_onCuts, free09_1_onCuts, free09_2_onCuts⟩

theorem free09 : Part false batch09Witnesses 3 828 := by
  unfold Part
  rw [exactList09]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free09_0, free09_1, free09_2⟩

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

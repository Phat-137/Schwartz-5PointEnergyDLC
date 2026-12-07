import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case free13_0 from batch13Witnesses 0 bits 83 axes [3600] claims 84 cuts [44, 94, 125, 140, 157, 174, 188, 196, 218, 222, 354] universal
geometric_case free13_1 from batch13Witnesses 1 bits 86 axes [3230] claims 12 cuts [44, 98, 133, 149, 167, 185, 200, 220, 231, 365] universal
geometric_case free13_2 from batch13Witnesses 2 bits 76 axes [3230] claims 8 cuts [51, 104, 122, 141, 156, 174, 280] universal

private lemma exactList13 : selected false batch13Witnesses = [
    batch13Witnesses[0]!, batch13Witnesses[1]!, batch13Witnesses[2]!] := by rfl

theorem free13_onCuts : ∀ w ∈ selected false batch13Witnesses, Endpoints.OnCuts w := by
  rw [exactList13]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free13_0_onCuts, free13_1_onCuts, free13_2_onCuts⟩

theorem free13 : Part false batch13Witnesses 3 104 := by
  unfold Part
  rw [exactList13]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free13_0, free13_1, free13_2⟩

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

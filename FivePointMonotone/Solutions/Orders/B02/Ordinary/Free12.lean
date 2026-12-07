import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case free12_0 from batch12Witnesses 0 bits 118 axes [3230] claims 40 cuts [39, 82, 130, 160, 182, 196, 212, 225, 240, 243, 391] universal
geometric_case free12_2 from batch12Witnesses 2 bits 103 axes [2650] claims 16 cuts [47, 104, 124, 142, 163, 183, 193, 334] universal
geometric_case free12_14 from batch12Witnesses 14 bits 61 axes [1660] claims 32 cuts [76, 121, 137, 198] universal

private lemma exactList12 : selected false batch12Witnesses = [
    batch12Witnesses[0]!, batch12Witnesses[2]!, batch12Witnesses[14]!] := by rfl

theorem free12_onCuts : ∀ w ∈ selected false batch12Witnesses, Endpoints.OnCuts w := by
  rw [exactList12]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free12_0_onCuts, free12_2_onCuts, free12_14_onCuts⟩

theorem free12 : Part false batch12Witnesses 3 88 := by
  unfold Part
  rw [exactList12]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free12_0, free12_2, free12_14⟩

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

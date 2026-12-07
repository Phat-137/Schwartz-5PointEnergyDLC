import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case free10_0 from batch10Witnesses 0 bits 125 axes [3230] claims 56 cuts [41, 90, 136, 152, 170, 188, 202, 225, 238, 404] universal
geometric_case free10_1 from batch10Witnesses 1 bits 109 axes [3230] claims 94 cuts [38, 88, 116, 129, 148, 161, 173, 182, 202, 204, 333] universal
geometric_case free10_2 from batch10Witnesses 2 bits 116 axes [2650] claims 13 cuts [51, 114, 133, 154, 172, 199, 219, 226, 347] universal

private lemma exactList10 : selected false batch10Witnesses = [
    batch10Witnesses[0]!, batch10Witnesses[1]!, batch10Witnesses[2]!] := by rfl

theorem free10_onCuts : ∀ w ∈ selected false batch10Witnesses, Endpoints.OnCuts w := by
  rw [exactList10]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free10_0_onCuts, free10_1_onCuts, free10_2_onCuts⟩

theorem free10 : Part false batch10Witnesses 3 163 := by
  unfold Part
  rw [exactList10]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free10_0, free10_1, free10_2⟩

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

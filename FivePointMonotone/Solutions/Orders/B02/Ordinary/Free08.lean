import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case free08_0 from batch08Witnesses 0 bits 146 axes [3230] claims 106 cuts [37, 73, 116, 159, 171, 195, 208, 225, 243, 259, 278, 293, 491] universal
geometric_case free08_1 from batch08Witnesses 1 bits 111 axes [2469] claims 56 cuts [69, 134, 167, 200, 228, 360] universal
geometric_case free08_2 from batch08Witnesses 2 bits 113 axes [2070] claims 50 cuts [79, 138, 181, 222, 229, 373] universal

private lemma exactList08 : selected false batch08Witnesses = [
    batch08Witnesses[0]!, batch08Witnesses[1]!, batch08Witnesses[2]!] := by rfl

theorem free08_onCuts : ∀ w ∈ selected false batch08Witnesses, Endpoints.OnCuts w := by
  rw [exactList08]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free08_0_onCuts, free08_1_onCuts, free08_2_onCuts⟩

theorem free08 : Part false batch08Witnesses 3 212 := by
  unfold Part
  rw [exactList08]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free08_0, free08_1, free08_2⟩

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case free01_0 from batch01Witnesses 0 bits 128 axes [4150] claims 90 cuts [29, 60, 97, 132, 168, 182, 196, 210, 220, 243, 250, 261, 276, 285, 286, 484] universal
geometric_case free01_1 from batch01Witnesses 1 bits 96 axes [2650] claims 120 cuts [50, 108, 138, 157, 186, 199, 219, 360] universal
geometric_case free01_2 from batch01Witnesses 2 bits 89 axes [2249] claims 64 cuts [73, 119, 159, 172, 287] universal
geometric_case free01_6 from batch01Witnesses 6 bits 53 axes [1939] claims 64 cuts [65, 115, 215] universal

private lemma exactList01 : selected false batch01Witnesses = [
    batch01Witnesses[0]!, batch01Witnesses[1]!, batch01Witnesses[2]!, batch01Witnesses[6]!] := by rfl

theorem free01_onCuts : ∀ w ∈ selected false batch01Witnesses, Endpoints.OnCuts w := by
  rw [exactList01]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free01_0_onCuts, free01_1_onCuts, free01_2_onCuts, free01_6_onCuts⟩

theorem free01 : Part false batch01Witnesses 4 338 := by
  unfold Part
  rw [exactList01]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free01_0, free01_1, free01_2, free01_6⟩

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

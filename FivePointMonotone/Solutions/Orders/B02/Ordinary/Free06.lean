import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case free06_0 from batch06Witnesses 0 bits 104 axes [4150] claims 131 cuts [32, 69, 109, 143, 153, 165, 178, 185, 192, 200, 211, 212, 349] universal
geometric_case free06_2 from batch06Witnesses 2 bits 100 axes [2650] claims 32 cuts [50, 100, 119, 140, 157, 177, 186, 307] universal

private lemma exactList06 : selected false batch06Witnesses = [
    batch06Witnesses[0]!, batch06Witnesses[2]!] := by rfl

theorem free06_onCuts : ∀ w ∈ selected false batch06Witnesses, Endpoints.OnCuts w := by
  rw [exactList06]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free06_0_onCuts, free06_2_onCuts⟩

theorem free06 : Part false batch06Witnesses 2 163 := by
  unfold Part
  rw [exactList06]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free06_0, free06_2⟩

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case free04_0 from batch04Witnesses 0 bits 94 axes [4150] claims 41 cuts [33, 72, 110, 146, 155, 172, 179, 190, 201, 211, 220, 232, 233, 386] universal
geometric_case free04_1 from batch04Witnesses 1 bits 131
    axes [160, 21, 480, 640, 800, 61, 71, 80, 90, 100, 110, 120, 130, 140, 2020]
    claims 102 cuts [73, 155, 201, 245, 265, 423] interior

private lemma exactList04 : selected false batch04Witnesses = [
    batch04Witnesses[0]!, batch04Witnesses[1]!] := by rfl

theorem free04_onCuts : ∀ w ∈ selected false batch04Witnesses, Endpoints.OnCuts w := by
  rw [exactList04]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free04_0_onCuts, free04_1_onCuts⟩

theorem free04 : Part false batch04Witnesses 2 143 := by
  unfold Part
  rw [exactList04]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free04_0, free04_1⟩

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

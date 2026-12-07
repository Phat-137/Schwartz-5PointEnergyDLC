import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case free14_0 from batch14Witnesses 0 bits 148 axes [2650] claims 8 cuts [47, 95, 149, 188, 211, 237, 257, 278, 296, 474] universal
geometric_case free14_1 from batch14Witnesses 1 bits 153 axes [2650] claims 220 cuts [45, 90, 142, 178, 202, 223, 243, 260, 279, 281, 467] universal
geometric_case free14_2 from batch14Witnesses 2 bits 108 axes [2650] claims 16 cuts [47, 107, 127, 148, 167, 182, 200, 201, 309] universal
geometric_case free14_3 from batch14Witnesses 3 bits 135
    axes [131, 260, 390, 41, 640, 760, 71, 80, 91, 100, 110, 1420]
    claims 20 cuts [82, 150, 199, 228, 380] interior
geometric_case free14_4 from batch14Witnesses 4 bits 66 axes [1959] claims 32 cuts [80, 119, 161, 175, 249] universal

private lemma exactList14 : selected false batch14Witnesses = [
      batch14Witnesses[0]!, batch14Witnesses[1]!, batch14Witnesses[2]!, batch14Witnesses[3]!,
      batch14Witnesses[4]!] := by rfl

theorem free14_onCuts : ∀ w ∈ selected false batch14Witnesses, Endpoints.OnCuts w := by
  rw [exactList14]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free14_0_onCuts, free14_1_onCuts, free14_2_onCuts, free14_3_onCuts, free14_4_onCuts⟩

theorem free14 : Part false batch14Witnesses 5 296 := by
  unfold Part
  rw [exactList14]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨free14_0, free14_1, free14_2, free14_3, free14_4⟩

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

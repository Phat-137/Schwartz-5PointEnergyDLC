import FivePointMonotone.Solutions.Orders.B02.Reinforced

namespace FivePointMonotone.Solutions.Orders.Batches.Reinforced
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case replay08_3 from batch08Witnesses 3 bits 121 axes [110] claims 1 cuts [143, 245, 329, 567]
geometric_case replay08_4 from batch08Witnesses 4 bits 121 axes [110] claims 1 cuts [142, 243, 506]
geometric_case replay08_5 from batch08Witnesses 5 bits 122 axes [110] claims 1 cuts [143, 245, 488]
geometric_case replay08_6 from batch08Witnesses 6 bits 120 axes [100] claims 1 cuts [141, 228, 470]
geometric_case replay08_7 from batch08Witnesses 7 bits 78 axes [110] claims 1 cuts [145, 236, 451]
geometric_case replay08_10 from batch08Witnesses 10 bits 122 axes [100] claims 1 cuts [154, 248, 480]
geometric_case replay08_11 from batch08Witnesses 11 bits 135 axes [100] claims 1 cuts [153, 236, 472]
geometric_case replay08_12 from batch08Witnesses 12 bits 116 axes [100] claims 1 cuts [146, 246, 462]
geometric_case replay08_15 from batch08Witnesses 15 bits 120 axes [100] claims 1 cuts [151, 249, 438]
geometric_case replay08_16 from batch08Witnesses 16 bits 112 axes [107] claims 1 cuts [140, 238, 431]
geometric_case replay08_19 from batch08Witnesses 19 bits 65 axes [107] claims 1 cuts [147, 232, 405]
geometric_case replay08_20 from batch08Witnesses 20 bits 109 axes [90] claims 1 cuts [146, 231, 399]
geometric_case replay08_22 from batch08Witnesses 22 bits 73 axes [100] claims 1 cuts [145, 237, 377]
geometric_case replay08_24 from batch08Witnesses 24 bits 98 axes [90] claims 1 cuts [154, 253, 439]
geometric_case replay08_25 from batch08Witnesses 25 bits 127 axes [90] claims 1 cuts [158, 253, 429]
geometric_case replay08_28 from batch08Witnesses 28 bits 103 axes [90] claims 1 cuts [153, 240, 406]
geometric_case replay08_30 from batch08Witnesses 30 bits 81 axes [100] claims 1 cuts [103, 216, 260]
geometric_case replay08_31 from batch08Witnesses 31 bits 63 axes [100] claims 1 cuts [136, 221, 308]
geometric_case replay08_75 from batch08Witnesses 75 bits 30 axes [119] claims 1 cuts []

theorem part08 : Part batch08Witnesses 19 := by
  have items : selected batch08Witnesses = [
      batch08Witnesses[3]!, batch08Witnesses[4]!, batch08Witnesses[5]!, batch08Witnesses[6]!,
      batch08Witnesses[7]!, batch08Witnesses[10]!, batch08Witnesses[11]!, batch08Witnesses[12]!,
      batch08Witnesses[15]!, batch08Witnesses[16]!, batch08Witnesses[19]!, batch08Witnesses[20]!,
      batch08Witnesses[22]!, batch08Witnesses[24]!, batch08Witnesses[25]!, batch08Witnesses[28]!,
      batch08Witnesses[30]!, batch08Witnesses[31]!, batch08Witnesses[75]!] := by rfl
  unfold Part
  rw [items]
  refine ⟨by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by decide +kernel, replay08_3⟩, ⟨by decide +kernel, replay08_4⟩,
      ⟨by decide +kernel, replay08_5⟩, ⟨by decide +kernel, replay08_6⟩,
      ⟨by decide +kernel, replay08_7⟩, ⟨by decide +kernel, replay08_10⟩,
      ⟨by decide +kernel, replay08_11⟩, ⟨by decide +kernel, replay08_12⟩,
      ⟨by decide +kernel, replay08_15⟩, ⟨by decide +kernel, replay08_16⟩,
      ⟨by decide +kernel, replay08_19⟩, ⟨by decide +kernel, replay08_20⟩,
      ⟨by decide +kernel, replay08_22⟩, ⟨by decide +kernel, replay08_24⟩,
      ⟨by decide +kernel, replay08_25⟩, ⟨by decide +kernel, replay08_28⟩,
      ⟨by decide +kernel, replay08_30⟩, ⟨by decide +kernel, replay08_31⟩,
      ⟨by decide +kernel, replay08_75⟩⟩

end FivePointMonotone.Solutions.Orders.Batches.Reinforced

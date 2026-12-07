import FivePointMonotone.Solutions.Orders.B02.Reinforced

namespace FivePointMonotone.Solutions.Orders.Batches.Reinforced
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case replay10_3 from batch10Witnesses 3 bits 128 axes [110] claims 1 cuts [143, 250, 340, 609]
geometric_case replay10_4 from batch10Witnesses 4 bits 115 axes [110] claims 1 cuts [144, 237, 466, 514]
geometric_case replay10_5 from batch10Witnesses 5 bits 95 axes [110] claims 1 cuts [143, 236, 370, 497]
geometric_case replay10_6 from batch10Witnesses 6 bits 108 axes [117] claims 1 cuts [144, 244, 480]
geometric_case replay10_7 from batch10Witnesses 7 bits 96 axes [110] claims 1 cuts [144, 234, 461]
geometric_case replay10_8 from batch10Witnesses 8 bits 124 axes [110] claims 1 cuts [144, 235, 443]
geometric_case replay10_9 from batch10Witnesses 9 bits 74 axes [117] claims 1 cuts [142, 227, 419]
geometric_case replay10_11 from batch10Witnesses 11 bits 126 axes [100] claims 1 cuts [149, 236, 475]
geometric_case replay10_14 from batch10Witnesses 14 bits 123 axes [100] claims 1 cuts [140, 230, 446]
geometric_case replay10_15 from batch10Witnesses 15 bits 88 axes [100] claims 1 cuts [149, 251, 439]
geometric_case replay10_17 from batch10Witnesses 17 bits 70 axes [100] claims 1 cuts [145, 237, 426]
geometric_case replay10_18 from batch10Witnesses 18 bits 86 axes [100] claims 1 cuts [146, 243, 415]
geometric_case replay10_19 from batch10Witnesses 19 bits 109 axes [100] claims 1 cuts [135, 233, 412]
geometric_case replay10_28 from batch10Witnesses 28 bits 84 axes [90] claims 1 cuts [147, 236, 402]
geometric_case replay10_32 from batch10Witnesses 32 bits 92 axes [95] claims 1 cuts [147, 224, 372]

theorem part10 : Part batch10Witnesses 15 := by
  have items : selected batch10Witnesses = [
      batch10Witnesses[3]!, batch10Witnesses[4]!, batch10Witnesses[5]!, batch10Witnesses[6]!,
      batch10Witnesses[7]!, batch10Witnesses[8]!, batch10Witnesses[9]!, batch10Witnesses[11]!,
      batch10Witnesses[14]!, batch10Witnesses[15]!, batch10Witnesses[17]!, batch10Witnesses[18]!,
      batch10Witnesses[19]!, batch10Witnesses[28]!, batch10Witnesses[32]!] := by rfl
  unfold Part
  rw [items]
  refine ⟨by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by decide +kernel, replay10_3⟩, ⟨by decide +kernel, replay10_4⟩,
      ⟨by decide +kernel, replay10_5⟩, ⟨by decide +kernel, replay10_6⟩,
      ⟨by decide +kernel, replay10_7⟩, ⟨by decide +kernel, replay10_8⟩,
      ⟨by decide +kernel, replay10_9⟩, ⟨by decide +kernel, replay10_11⟩,
      ⟨by decide +kernel, replay10_14⟩, ⟨by decide +kernel, replay10_15⟩,
      ⟨by decide +kernel, replay10_17⟩, ⟨by decide +kernel, replay10_18⟩,
      ⟨by decide +kernel, replay10_19⟩, ⟨by decide +kernel, replay10_28⟩,
      ⟨by decide +kernel, replay10_32⟩⟩

end FivePointMonotone.Solutions.Orders.Batches.Reinforced

import FivePointMonotone.Solutions.Orders.B02.Reinforced

namespace FivePointMonotone.Solutions.Orders.Batches.Reinforced
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case replay07_1 from batch07Witnesses 1 bits 248 axes [100] claims 1 cuts [120, 205, 289, 533]
geometric_case replay07_2 from batch07Witnesses 2 bits 103 axes [100] claims 1 cuts [138, 222, 458]
geometric_case replay07_3 from batch07Witnesses 3 bits 131 axes [110] claims 1 cuts [144, 241, 330, 571]
geometric_case replay07_4 from batch07Witnesses 4 bits 140 axes [110] claims 1 cuts [140, 232, 387, 507]
geometric_case replay07_5 from batch07Witnesses 5 bits 135 axes [110] claims 1 cuts [146, 230, 488]
geometric_case replay07_6 from batch07Witnesses 6 bits 132 axes [100] claims 1 cuts [146, 227, 471]
geometric_case replay07_8 from batch07Witnesses 8 bits 148 axes [100] claims 1 cuts [157, 243, 478, 527]
geometric_case replay07_9 from batch07Witnesses 9 bits 113 axes [118] claims 1 cuts [139, 227, 415]
geometric_case replay07_10 from batch07Witnesses 10 bits 142 axes [100] claims 1 cuts [155, 250, 483]
geometric_case replay07_11 from batch07Witnesses 11 bits 126 axes [100] claims 1 cuts [158, 242, 473]
geometric_case replay07_12 from batch07Witnesses 12 bits 129 axes [100] claims 1 cuts [149, 243, 460]
geometric_case replay07_13 from batch07Witnesses 13 bits 117 axes [100] claims 1 cuts [153, 254, 451]
geometric_case replay07_15 from batch07Witnesses 15 bits 86 axes [110] claims 1 cuts [128, 206, 361]
geometric_case replay07_18 from batch07Witnesses 18 bits 88 axes [107] claims 1 cuts [150, 250, 414]
geometric_case replay07_20 from batch07Witnesses 20 bits 81 axes [107] claims 1 cuts [148, 237, 402]
geometric_case replay07_21 from batch07Witnesses 21 bits 88 axes [100] claims 1 cuts [147, 241, 385]
geometric_case replay07_22 from batch07Witnesses 22 bits 60 axes [110] claims 1 cuts [121, 207, 316]
geometric_case replay07_23 from batch07Witnesses 23 bits 106 axes [90] claims 1 cuts [158, 260, 459]
geometric_case replay07_27 from batch07Witnesses 27 bits 107 axes [90] claims 1 cuts [149, 241, 411]
geometric_case replay07_28 from batch07Witnesses 28 bits 52 axes [107] claims 1 cuts [140, 325]
geometric_case replay07_29 from batch07Witnesses 29 bits 74 axes [90] claims 1 cuts [158, 263, 393]

theorem part07 : Part batch07Witnesses 21 := by
  have items : selected batch07Witnesses = [
      batch07Witnesses[1]!, batch07Witnesses[2]!, batch07Witnesses[3]!, batch07Witnesses[4]!,
      batch07Witnesses[5]!, batch07Witnesses[6]!, batch07Witnesses[8]!, batch07Witnesses[9]!,
      batch07Witnesses[10]!, batch07Witnesses[11]!, batch07Witnesses[12]!, batch07Witnesses[13]!,
      batch07Witnesses[15]!, batch07Witnesses[18]!, batch07Witnesses[20]!, batch07Witnesses[21]!,
      batch07Witnesses[22]!, batch07Witnesses[23]!, batch07Witnesses[27]!, batch07Witnesses[28]!,
      batch07Witnesses[29]!] := by rfl
  unfold Part
  rw [items]
  refine ⟨by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by decide +kernel, replay07_1⟩, ⟨by decide +kernel, replay07_2⟩,
      ⟨by decide +kernel, replay07_3⟩, ⟨by decide +kernel, replay07_4⟩,
      ⟨by decide +kernel, replay07_5⟩, ⟨by decide +kernel, replay07_6⟩,
      ⟨by decide +kernel, replay07_8⟩, ⟨by decide +kernel, replay07_9⟩,
      ⟨by decide +kernel, replay07_10⟩, ⟨by decide +kernel, replay07_11⟩,
      ⟨by decide +kernel, replay07_12⟩, ⟨by decide +kernel, replay07_13⟩,
      ⟨by decide +kernel, replay07_15⟩, ⟨by decide +kernel, replay07_18⟩,
      ⟨by decide +kernel, replay07_20⟩, ⟨by decide +kernel, replay07_21⟩,
      ⟨by decide +kernel, replay07_22⟩, ⟨by decide +kernel, replay07_23⟩,
      ⟨by decide +kernel, replay07_27⟩, ⟨by decide +kernel, replay07_28⟩,
      ⟨by decide +kernel, replay07_29⟩⟩

end FivePointMonotone.Solutions.Orders.Batches.Reinforced

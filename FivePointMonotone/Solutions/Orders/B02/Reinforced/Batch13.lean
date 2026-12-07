import FivePointMonotone.Solutions.Orders.B02.Reinforced

namespace FivePointMonotone.Solutions.Orders.Batches.Reinforced
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case replay13_3 from batch13Witnesses 3 bits 132 axes [110] claims 1 cuts [142, 241, 352, 574]
geometric_case replay13_4 from batch13Witnesses 4 bits 125 axes [110] claims 1 cuts [147, 237, 509]
geometric_case replay13_5 from batch13Witnesses 5 bits 143 axes [110] claims 1 cuts [145, 229, 445, 493]
geometric_case replay13_6 from batch13Witnesses 6 bits 131 axes [110] claims 1 cuts [145, 232, 477]
geometric_case replay13_7 from batch13Witnesses 7 bits 110 axes [110] claims 1 cuts [144, 231, 453]
geometric_case replay13_8 from batch13Witnesses 8 bits 118 axes [101] claims 1 cuts [145, 225, 438]
geometric_case replay13_9 from batch13Witnesses 9 bits 116 axes [100] claims 1 cuts [165, 261, 520]
geometric_case replay13_10 from batch13Witnesses 10 bits 113 axes [100] claims 1 cuts [163, 259, 487]
geometric_case replay13_11 from batch13Witnesses 11 bits 139 axes [100] claims 1 cuts [146, 240, 474]
geometric_case replay13_12 from batch13Witnesses 12 bits 104 axes [100] claims 1 cuts [146, 239, 462]
geometric_case replay13_13 from batch13Witnesses 13 bits 42 axes [110] claims 1 cuts [130, 223, 377]
geometric_case replay13_18 from batch13Witnesses 18 bits 116 axes [100] claims 1 cuts [142, 232, 415]
geometric_case replay13_19 from batch13Witnesses 19 bits 54 axes [120] claims 1 cuts [131, 213, 338]
geometric_case replay13_20 from batch13Witnesses 20 bits 93 axes [107] claims 1 cuts [147, 296, 398]
geometric_case replay13_24 from batch13Witnesses 24 bits 57 axes [100] claims 1 cuts [139, 227, 358]
geometric_case replay13_29 from batch13Witnesses 29 bits 42 axes [110] claims 1 cuts [140, 228, 319]
geometric_case replay13_67 from batch13Witnesses 67 bits 35 axes [100] claims 1 cuts []
geometric_case replay13_78 from batch13Witnesses 78 bits 41 axes [100] claims 1 cuts []
geometric_case replay13_83 from batch13Witnesses 83 bits 69 axes [53] claims 1 cuts []

theorem part13 : Part batch13Witnesses 19 := by
  have items : selected batch13Witnesses = [
      batch13Witnesses[3]!, batch13Witnesses[4]!, batch13Witnesses[5]!, batch13Witnesses[6]!,
      batch13Witnesses[7]!, batch13Witnesses[8]!, batch13Witnesses[9]!, batch13Witnesses[10]!,
      batch13Witnesses[11]!, batch13Witnesses[12]!, batch13Witnesses[13]!, batch13Witnesses[18]!,
      batch13Witnesses[19]!, batch13Witnesses[20]!, batch13Witnesses[24]!, batch13Witnesses[29]!,
      batch13Witnesses[67]!, batch13Witnesses[78]!, batch13Witnesses[83]!] := by rfl
  unfold Part
  rw [items]
  refine ⟨by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by decide +kernel, replay13_3⟩, ⟨by decide +kernel, replay13_4⟩,
      ⟨by decide +kernel, replay13_5⟩, ⟨by decide +kernel, replay13_6⟩,
      ⟨by decide +kernel, replay13_7⟩, ⟨by decide +kernel, replay13_8⟩,
      ⟨by decide +kernel, replay13_9⟩, ⟨by decide +kernel, replay13_10⟩,
      ⟨by decide +kernel, replay13_11⟩, ⟨by decide +kernel, replay13_12⟩,
      ⟨by decide +kernel, replay13_13⟩, ⟨by decide +kernel, replay13_18⟩,
      ⟨by decide +kernel, replay13_19⟩, ⟨by decide +kernel, replay13_20⟩,
      ⟨by decide +kernel, replay13_24⟩, ⟨by decide +kernel, replay13_29⟩,
      ⟨by decide +kernel, replay13_67⟩, ⟨by decide +kernel, replay13_78⟩,
      ⟨by decide +kernel, replay13_83⟩⟩

end FivePointMonotone.Solutions.Orders.Batches.Reinforced

import FivePointMonotone.Solutions.Orders.B02.Reinforced

namespace FivePointMonotone.Solutions.Orders.Batches.Reinforced
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case replay12_1 from batch12Witnesses 1 bits 193 axes [100] claims 1 cuts [120, 192, 460]
geometric_case replay12_3 from batch12Witnesses 3 bits 109 axes [110] claims 1 cuts [143, 251, 337, 580]
geometric_case replay12_4 from batch12Witnesses 4 bits 127 axes [110] claims 1 cuts [141, 241, 355, 515]
geometric_case replay12_5 from batch12Witnesses 5 bits 126 axes [100] claims 1 cuts [140, 237, 436, 497]
geometric_case replay12_6 from batch12Witnesses 6 bits 115 axes [100] claims 1 cuts [142, 240, 420, 482]
geometric_case replay12_7 from batch12Witnesses 7 bits 104 axes [110] claims 1 cuts [144, 243, 458]
geometric_case replay12_8 from batch12Witnesses 8 bits 95 axes [110] claims 1 cuts [142, 237, 443]
geometric_case replay12_9 from batch12Witnesses 9 bits 74 axes [120] claims 1 cuts [146, 233, 422]
geometric_case replay12_10 from batch12Witnesses 10 bits 161 axes [100] claims 1 cuts [159, 252, 491]
geometric_case replay12_11 from batch12Witnesses 11 bits 98 axes [100] claims 1 cuts [156, 255, 476]
geometric_case replay12_12 from batch12Witnesses 12 bits 75 axes [110] claims 1 cuts [148, 253, 464]
geometric_case replay12_15 from batch12Witnesses 15 bits 109 axes [100] claims 1 cuts [140, 234, 438]
geometric_case replay12_16 from batch12Witnesses 16 bits 112 axes [100] claims 1 cuts [149, 246, 435]
geometric_case replay12_17 from batch12Witnesses 17 bits 124 axes [100] claims 1 cuts [142, 229, 427]
geometric_case replay12_18 from batch12Witnesses 18 bits 93 axes [100] claims 1 cuts [135, 231, 415]
geometric_case replay12_19 from batch12Witnesses 19 bits 100 axes [100] claims 1 cuts [132, 227, 406]
geometric_case replay12_20 from batch12Witnesses 20 bits 91 axes [100] claims 1 cuts [146, 239, 400]
geometric_case replay12_22 from batch12Witnesses 22 bits 95 axes [100] claims 1 cuts [142, 221, 380]
geometric_case replay12_23 from batch12Witnesses 23 bits 109 axes [112] claims 1 cuts [140, 254, 363]
geometric_case replay12_26 from batch12Witnesses 26 bits 92 axes [100] claims 1 cuts [140, 230, 340]
geometric_case replay12_28 from batch12Witnesses 28 bits 63 axes [100] claims 1 cuts [141, 231, 328]
geometric_case replay12_35 from batch12Witnesses 35 bits 51 axes [110] claims 1 cuts [134, 286]
geometric_case replay12_48 from batch12Witnesses 48 bits 57 axes [90] claims 1 cuts [144, 278]
geometric_case replay12_56 from batch12Witnesses 56 bits 82 axes [80] claims 1 cuts [123, 243]

theorem part12 : Part batch12Witnesses 24 := by
  have items : selected batch12Witnesses = [
      batch12Witnesses[1]!, batch12Witnesses[3]!, batch12Witnesses[4]!, batch12Witnesses[5]!,
      batch12Witnesses[6]!, batch12Witnesses[7]!, batch12Witnesses[8]!, batch12Witnesses[9]!,
      batch12Witnesses[10]!, batch12Witnesses[11]!, batch12Witnesses[12]!, batch12Witnesses[15]!,
      batch12Witnesses[16]!, batch12Witnesses[17]!, batch12Witnesses[18]!, batch12Witnesses[19]!,
      batch12Witnesses[20]!, batch12Witnesses[22]!, batch12Witnesses[23]!, batch12Witnesses[26]!,
      batch12Witnesses[28]!, batch12Witnesses[35]!, batch12Witnesses[48]!, batch12Witnesses[56]!] := by rfl
  unfold Part
  rw [items]
  refine ⟨by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by decide +kernel, replay12_1⟩, ⟨by decide +kernel, replay12_3⟩,
      ⟨by decide +kernel, replay12_4⟩, ⟨by decide +kernel, replay12_5⟩,
      ⟨by decide +kernel, replay12_6⟩, ⟨by decide +kernel, replay12_7⟩,
      ⟨by decide +kernel, replay12_8⟩, ⟨by decide +kernel, replay12_9⟩,
      ⟨by decide +kernel, replay12_10⟩, ⟨by decide +kernel, replay12_11⟩,
      ⟨by decide +kernel, replay12_12⟩, ⟨by decide +kernel, replay12_15⟩,
      ⟨by decide +kernel, replay12_16⟩, ⟨by decide +kernel, replay12_17⟩,
      ⟨by decide +kernel, replay12_18⟩, ⟨by decide +kernel, replay12_19⟩,
      ⟨by decide +kernel, replay12_20⟩, ⟨by decide +kernel, replay12_22⟩,
      ⟨by decide +kernel, replay12_23⟩, ⟨by decide +kernel, replay12_26⟩,
      ⟨by decide +kernel, replay12_28⟩, ⟨by decide +kernel, replay12_35⟩,
      ⟨by decide +kernel, replay12_48⟩, ⟨by decide +kernel, replay12_56⟩⟩

end FivePointMonotone.Solutions.Orders.Batches.Reinforced

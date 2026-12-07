import FivePointMonotone.Solutions.Orders.B02.Reinforced

namespace FivePointMonotone.Solutions.Orders.Batches.Reinforced
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case replay01_3 from batch01Witnesses 3 bits 130 axes [110] claims 1 cuts [143, 244, 374, 530]
geometric_case replay01_4 from batch01Witnesses 4 bits 145 axes [110] claims 1 cuts [145, 233, 474, 500]
geometric_case replay01_5 from batch01Witnesses 5 bits 128 axes [101] claims 1 cuts [141, 237, 384, 483]
geometric_case replay01_7 from batch01Witnesses 7 bits 87 axes [117] claims 1 cuts [146, 229, 445]
geometric_case replay01_8 from batch01Witnesses 8 bits 86 axes [110] claims 1 cuts [142, 236, 420]
geometric_case replay01_9 from batch01Witnesses 9 bits 123 axes [100] claims 1 cuts [151, 244, 494]
geometric_case replay01_10 from batch01Witnesses 10 bits 104 axes [100] claims 1 cuts [148, 243, 475]
geometric_case replay01_11 from batch01Witnesses 11 bits 71 axes [100] claims 1 cuts [156, 245, 466]
geometric_case replay01_12 from batch01Witnesses 12 bits 105 axes [109] claims 1 cuts [148, 255, 454]
geometric_case replay01_13 from batch01Witnesses 13 bits 98 axes [100] claims 1 cuts [144, 236, 445]
geometric_case replay01_14 from batch01Witnesses 14 bits 116 axes [100] claims 1 cuts [146, 245, 440]
geometric_case replay01_15 from batch01Witnesses 15 bits 138 axes [100] claims 1 cuts [146, 231, 434]
geometric_case replay01_16 from batch01Witnesses 16 bits 89 axes [100] claims 1 cuts [149, 240, 423]
geometric_case replay01_17 from batch01Witnesses 17 bits 108 axes [100] claims 1 cuts [138, 229, 418]
geometric_case replay01_21 from batch01Witnesses 21 bits 70 axes [107] claims 1 cuts [148, 250, 380]
geometric_case replay01_22 from batch01Witnesses 22 bits 78 axes [100] claims 1 cuts [138, 225, 366]
geometric_case replay01_36 from batch01Witnesses 36 bits 45 axes [100] claims 1 cuts [136, 276]
geometric_case replay01_38 from batch01Witnesses 38 bits 63 axes [90] claims 1 cuts [150, 300, 331]
geometric_case replay01_65 from batch01Witnesses 65 bits 38 axes [119] claims 1 cuts []
geometric_case replay01_83 from batch01Witnesses 83 bits 61 axes [54] claims 1 cuts []

theorem part01 : Part batch01Witnesses 20 := by
  have items : selected batch01Witnesses = [
      batch01Witnesses[3]!, batch01Witnesses[4]!, batch01Witnesses[5]!, batch01Witnesses[7]!,
      batch01Witnesses[8]!, batch01Witnesses[9]!, batch01Witnesses[10]!, batch01Witnesses[11]!,
      batch01Witnesses[12]!, batch01Witnesses[13]!, batch01Witnesses[14]!, batch01Witnesses[15]!,
      batch01Witnesses[16]!, batch01Witnesses[17]!, batch01Witnesses[21]!, batch01Witnesses[22]!,
      batch01Witnesses[36]!, batch01Witnesses[38]!, batch01Witnesses[65]!, batch01Witnesses[83]!] := by rfl
  unfold Part
  rw [items]
  refine ⟨by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by decide +kernel, replay01_3⟩, ⟨by decide +kernel, replay01_4⟩,
      ⟨by decide +kernel, replay01_5⟩, ⟨by decide +kernel, replay01_7⟩,
      ⟨by decide +kernel, replay01_8⟩, ⟨by decide +kernel, replay01_9⟩,
      ⟨by decide +kernel, replay01_10⟩, ⟨by decide +kernel, replay01_11⟩,
      ⟨by decide +kernel, replay01_12⟩, ⟨by decide +kernel, replay01_13⟩,
      ⟨by decide +kernel, replay01_14⟩, ⟨by decide +kernel, replay01_15⟩,
      ⟨by decide +kernel, replay01_16⟩, ⟨by decide +kernel, replay01_17⟩,
      ⟨by decide +kernel, replay01_21⟩, ⟨by decide +kernel, replay01_22⟩,
      ⟨by decide +kernel, replay01_36⟩, ⟨by decide +kernel, replay01_38⟩,
      ⟨by decide +kernel, replay01_65⟩, ⟨by decide +kernel, replay01_83⟩⟩

end FivePointMonotone.Solutions.Orders.Batches.Reinforced

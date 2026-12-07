import FivePointMonotone.Solutions.Orders.B02.Reinforced

namespace FivePointMonotone.Solutions.Orders.Batches.Reinforced
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case replay05_1 from batch05Witnesses 1 bits 196 axes [110] claims 1 cuts [122, 212, 340, 515]
geometric_case replay05_3 from batch05Witnesses 3 bits 116 axes [110] claims 1 cuts [144, 244, 425, 537]
geometric_case replay05_4 from batch05Witnesses 4 bits 136 axes [110] claims 1 cuts [141, 242, 364, 505]
geometric_case replay05_5 from batch05Witnesses 5 bits 141 axes [110] claims 1 cuts [140, 230, 487]
geometric_case replay05_6 from batch05Witnesses 6 bits 116 axes [118] claims 1 cuts [146, 242, 468]
geometric_case replay05_7 from batch05Witnesses 7 bits 117 axes [110] claims 1 cuts [137, 224, 450]
geometric_case replay05_8 from batch05Witnesses 8 bits 117 axes [100] claims 1 cuts [154, 254, 442, 525]
geometric_case replay05_9 from batch05Witnesses 9 bits 100 axes [101] claims 1 cuts [142, 228, 413]
geometric_case replay05_10 from batch05Witnesses 10 bits 111 axes [100] claims 1 cuts [153, 249, 478]
geometric_case replay05_11 from batch05Witnesses 11 bits 101 axes [110] claims 1 cuts [134, 217, 389]
geometric_case replay05_12 from batch05Witnesses 12 bits 95 axes [90] claims 1 cuts [155, 250, 459]
geometric_case replay05_13 from batch05Witnesses 13 bits 82 axes [110] claims 1 cuts [126, 205, 370]
geometric_case replay05_14 from batch05Witnesses 14 bits 138 axes [100] claims 1 cuts [149, 238, 443]
geometric_case replay05_16 from batch05Witnesses 16 bits 101 axes [90] claims 1 cuts [143, 236, 431]
geometric_case replay05_17 from batch05Witnesses 17 bits 113 axes [100] claims 1 cuts [143, 238, 420]
geometric_case replay05_18 from batch05Witnesses 18 bits 75 axes [100] claims 1 cuts [151, 244, 413]
geometric_case replay05_20 from batch05Witnesses 20 bits 100 axes [100] claims 1 cuts [145, 229, 396]
geometric_case replay05_22 from batch05Witnesses 22 bits 81 axes [100] claims 1 cuts [144, 228, 376]
geometric_case replay05_23 from batch05Witnesses 23 bits 105 axes [90] claims 1 cuts [157, 257, 448]
geometric_case replay05_25 from batch05Witnesses 25 bits 93 axes [107] claims 1 cuts [140, 222, 349]
geometric_case replay05_35 from batch05Witnesses 35 bits 76 axes [90] claims 1 cuts [161, 356]
geometric_case replay05_39 from batch05Witnesses 39 bits 102 axes [90] claims 1 cuts [120, 266]
geometric_case replay05_57 from batch05Witnesses 57 bits 77 axes [80] claims 1 cuts [152, 305]
geometric_case replay05_77 from batch05Witnesses 77 bits 35 axes [100] claims 1 cuts []
geometric_case replay05_83 from batch05Witnesses 83 bits 49 axes [109] claims 1 cuts []

theorem part05 : Part batch05Witnesses 25 := by
  have items : selected batch05Witnesses = [
      batch05Witnesses[1]!, batch05Witnesses[3]!, batch05Witnesses[4]!, batch05Witnesses[5]!,
      batch05Witnesses[6]!, batch05Witnesses[7]!, batch05Witnesses[8]!, batch05Witnesses[9]!,
      batch05Witnesses[10]!, batch05Witnesses[11]!, batch05Witnesses[12]!, batch05Witnesses[13]!,
      batch05Witnesses[14]!, batch05Witnesses[16]!, batch05Witnesses[17]!, batch05Witnesses[18]!,
      batch05Witnesses[20]!, batch05Witnesses[22]!, batch05Witnesses[23]!, batch05Witnesses[25]!,
      batch05Witnesses[35]!, batch05Witnesses[39]!, batch05Witnesses[57]!, batch05Witnesses[77]!,
      batch05Witnesses[83]!] := by rfl
  unfold Part
  rw [items]
  refine ⟨by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by decide +kernel, replay05_1⟩, ⟨by decide +kernel, replay05_3⟩,
      ⟨by decide +kernel, replay05_4⟩, ⟨by decide +kernel, replay05_5⟩,
      ⟨by decide +kernel, replay05_6⟩, ⟨by decide +kernel, replay05_7⟩,
      ⟨by decide +kernel, replay05_8⟩, ⟨by decide +kernel, replay05_9⟩,
      ⟨by decide +kernel, replay05_10⟩, ⟨by decide +kernel, replay05_11⟩,
      ⟨by decide +kernel, replay05_12⟩, ⟨by decide +kernel, replay05_13⟩,
      ⟨by decide +kernel, replay05_14⟩, ⟨by decide +kernel, replay05_16⟩,
      ⟨by decide +kernel, replay05_17⟩, ⟨by decide +kernel, replay05_18⟩,
      ⟨by decide +kernel, replay05_20⟩, ⟨by decide +kernel, replay05_22⟩,
      ⟨by decide +kernel, replay05_23⟩, ⟨by decide +kernel, replay05_25⟩,
      ⟨by decide +kernel, replay05_35⟩, ⟨by decide +kernel, replay05_39⟩,
      ⟨by decide +kernel, replay05_57⟩, ⟨by decide +kernel, replay05_77⟩,
      ⟨by decide +kernel, replay05_83⟩⟩

end FivePointMonotone.Solutions.Orders.Batches.Reinforced

import FivePointMonotone.Solutions.Orders.B02.Reinforced

namespace FivePointMonotone.Solutions.Orders.Batches.Reinforced
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case replay06_1 from batch06Witnesses 1 bits 148 axes [130] claims 1 cuts [127, 224, 295, 517]
geometric_case replay06_3 from batch06Witnesses 3 bits 102 axes [110] claims 1 cuts [143, 252, 369, 564]
geometric_case replay06_4 from batch06Witnesses 4 bits 126 axes [110] claims 1 cuts [143, 242, 409, 506]
geometric_case replay06_5 from batch06Witnesses 5 bits 79 axes [117] claims 1 cuts [142, 242, 391, 487]
geometric_case replay06_7 from batch06Witnesses 7 bits 90 axes [100] claims 1 cuts [145, 232, 450]
geometric_case replay06_8 from batch06Witnesses 8 bits 124 axes [100] claims 1 cuts [144, 222, 434]
geometric_case replay06_9 from batch06Witnesses 9 bits 95 axes [110] claims 1 cuts [138, 222, 414]
geometric_case replay06_10 from batch06Witnesses 10 bits 109 axes [100] claims 1 cuts [156, 249, 479]
geometric_case replay06_11 from batch06Witnesses 11 bits 114 axes [100] claims 1 cuts [149, 250, 471]
geometric_case replay06_12 from batch06Witnesses 12 bits 80 axes [110] claims 1 cuts [139, 218, 380]
geometric_case replay06_14 from batch06Witnesses 14 bits 100 axes [100] claims 1 cuts [149, 230, 444]
geometric_case replay06_15 from batch06Witnesses 15 bits 67 axes [110] claims 1 cuts [130, 216, 361]
geometric_case replay06_16 from batch06Witnesses 16 bits 98 axes [100] claims 1 cuts [150, 245, 432]
geometric_case replay06_17 from batch06Witnesses 17 bits 103 axes [107] claims 1 cuts [138, 240, 421]
geometric_case replay06_20 from batch06Witnesses 20 bits 93 axes [107] claims 1 cuts [145, 236, 402]
geometric_case replay06_21 from batch06Witnesses 21 bits 69 axes [100] claims 1 cuts [155, 244, 385]
geometric_case replay06_22 from batch06Witnesses 22 bits 54 axes [110] claims 1 cuts [132, 230, 316]
geometric_case replay06_25 from batch06Witnesses 25 bits 61 axes [100] claims 1 cuts [132, 208, 348]
geometric_case replay06_32 from batch06Witnesses 32 bits 85 axes [90] claims 1 cuts [152, 239, 372]
geometric_case replay06_42 from batch06Witnesses 42 bits 91 axes [80] claims 1 cuts [109, 251]
geometric_case replay06_50 from batch06Witnesses 50 bits 37 axes [100] claims 1 cuts [124, 218]
geometric_case replay06_65 from batch06Witnesses 65 bits 55 axes [100] claims 1 cuts []

theorem part06 : Part batch06Witnesses 22 := by
  have items : selected batch06Witnesses = [
      batch06Witnesses[1]!, batch06Witnesses[3]!, batch06Witnesses[4]!, batch06Witnesses[5]!,
      batch06Witnesses[7]!, batch06Witnesses[8]!, batch06Witnesses[9]!, batch06Witnesses[10]!,
      batch06Witnesses[11]!, batch06Witnesses[12]!, batch06Witnesses[14]!, batch06Witnesses[15]!,
      batch06Witnesses[16]!, batch06Witnesses[17]!, batch06Witnesses[20]!, batch06Witnesses[21]!,
      batch06Witnesses[22]!, batch06Witnesses[25]!, batch06Witnesses[32]!, batch06Witnesses[42]!,
      batch06Witnesses[50]!, batch06Witnesses[65]!] := by rfl
  unfold Part
  rw [items]
  refine ⟨by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by decide +kernel, replay06_1⟩, ⟨by decide +kernel, replay06_3⟩,
      ⟨by decide +kernel, replay06_4⟩, ⟨by decide +kernel, replay06_5⟩,
      ⟨by decide +kernel, replay06_7⟩, ⟨by decide +kernel, replay06_8⟩,
      ⟨by decide +kernel, replay06_9⟩, ⟨by decide +kernel, replay06_10⟩,
      ⟨by decide +kernel, replay06_11⟩, ⟨by decide +kernel, replay06_12⟩,
      ⟨by decide +kernel, replay06_14⟩, ⟨by decide +kernel, replay06_15⟩,
      ⟨by decide +kernel, replay06_16⟩, ⟨by decide +kernel, replay06_17⟩,
      ⟨by decide +kernel, replay06_20⟩, ⟨by decide +kernel, replay06_21⟩,
      ⟨by decide +kernel, replay06_22⟩, ⟨by decide +kernel, replay06_25⟩,
      ⟨by decide +kernel, replay06_32⟩, ⟨by decide +kernel, replay06_42⟩,
      ⟨by decide +kernel, replay06_50⟩, ⟨by decide +kernel, replay06_65⟩⟩

end FivePointMonotone.Solutions.Orders.Batches.Reinforced

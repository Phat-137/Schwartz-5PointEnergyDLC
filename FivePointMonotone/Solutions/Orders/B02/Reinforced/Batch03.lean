import FivePointMonotone.Solutions.Orders.B02.Reinforced

namespace FivePointMonotone.Solutions.Orders.Batches.Reinforced
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case replay03_1 from batch03Witnesses 1 bits 205 axes [110] claims 1 cuts [123, 209, 294, 510]
geometric_case replay03_3 from batch03Witnesses 3 bits 99 axes [118] claims 1 cuts [141, 244, 329, 533]
geometric_case replay03_4 from batch03Witnesses 4 bits 132 axes [110] claims 1 cuts [144, 242, 472, 504]
geometric_case replay03_5 from batch03Witnesses 5 bits 124 axes [110] claims 1 cuts [142, 241, 486]
geometric_case replay03_6 from batch03Witnesses 6 bits 136 axes [111] claims 1 cuts [145, 227, 466]
geometric_case replay03_7 from batch03Witnesses 7 bits 95 axes [117] claims 1 cuts [145, 240, 446]
geometric_case replay03_8 from batch03Witnesses 8 bits 105 axes [110] claims 1 cuts [142, 224, 433]
geometric_case replay03_10 from batch03Witnesses 10 bits 61 axes [110] claims 1 cuts [131, 224, 395]
geometric_case replay03_14 from batch03Witnesses 14 bits 122 axes [100] claims 1 cuts [148, 240, 443]
geometric_case replay03_15 from batch03Witnesses 15 bits 111 axes [90] claims 1 cuts [143, 237, 436]
geometric_case replay03_16 from batch03Witnesses 16 bits 116 axes [100] claims 1 cuts [149, 246, 428]
geometric_case replay03_20 from batch03Witnesses 20 bits 68 axes [107] claims 1 cuts [145, 234, 394]
geometric_case replay03_21 from batch03Witnesses 21 bits 109 axes [100] claims 1 cuts [136, 224, 384]
geometric_case replay03_23 from batch03Witnesses 23 bits 115 axes [90] claims 1 cuts [149, 246, 447]
geometric_case replay03_25 from batch03Witnesses 25 bits 122 axes [90] claims 1 cuts [158, 258, 422]
geometric_case replay03_27 from batch03Witnesses 27 bits 114 axes [90] claims 1 cuts [133, 206, 329]
geometric_case replay03_29 from batch03Witnesses 29 bits 50 axes [100] claims 1 cuts [145, 316]
geometric_case replay03_36 from batch03Witnesses 36 bits 64 axes [90] claims 1 cuts [157, 271, 341]
geometric_case replay03_41 from batch03Witnesses 41 bits 72 axes [90] claims 1 cuts [144, 312]
geometric_case replay03_52 from batch03Witnesses 52 bits 46 axes [24] claims 1 cuts [75, 172]
geometric_case replay03_62 from batch03Witnesses 62 bits 97 axes [24] claims 1 cuts [104, 222]
geometric_case replay03_86 from batch03Witnesses 86 bits 35 axes [90] claims 1 cuts []

theorem part03 : Part batch03Witnesses 22 := by
  have items : selected batch03Witnesses = [
      batch03Witnesses[1]!, batch03Witnesses[3]!, batch03Witnesses[4]!, batch03Witnesses[5]!,
      batch03Witnesses[6]!, batch03Witnesses[7]!, batch03Witnesses[8]!, batch03Witnesses[10]!,
      batch03Witnesses[14]!, batch03Witnesses[15]!, batch03Witnesses[16]!, batch03Witnesses[20]!,
      batch03Witnesses[21]!, batch03Witnesses[23]!, batch03Witnesses[25]!, batch03Witnesses[27]!,
      batch03Witnesses[29]!, batch03Witnesses[36]!, batch03Witnesses[41]!, batch03Witnesses[52]!,
      batch03Witnesses[62]!, batch03Witnesses[86]!] := by rfl
  unfold Part
  rw [items]
  refine ⟨by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by decide +kernel, replay03_1⟩, ⟨by decide +kernel, replay03_3⟩,
      ⟨by decide +kernel, replay03_4⟩, ⟨by decide +kernel, replay03_5⟩,
      ⟨by decide +kernel, replay03_6⟩, ⟨by decide +kernel, replay03_7⟩,
      ⟨by decide +kernel, replay03_8⟩, ⟨by decide +kernel, replay03_10⟩,
      ⟨by decide +kernel, replay03_14⟩, ⟨by decide +kernel, replay03_15⟩,
      ⟨by decide +kernel, replay03_16⟩, ⟨by decide +kernel, replay03_20⟩,
      ⟨by decide +kernel, replay03_21⟩, ⟨by decide +kernel, replay03_23⟩,
      ⟨by decide +kernel, replay03_25⟩, ⟨by decide +kernel, replay03_27⟩,
      ⟨by decide +kernel, replay03_29⟩, ⟨by decide +kernel, replay03_36⟩,
      ⟨by decide +kernel, replay03_41⟩, ⟨by decide +kernel, replay03_52⟩,
      ⟨by decide +kernel, replay03_62⟩, ⟨by decide +kernel, replay03_86⟩⟩

end FivePointMonotone.Solutions.Orders.Batches.Reinforced

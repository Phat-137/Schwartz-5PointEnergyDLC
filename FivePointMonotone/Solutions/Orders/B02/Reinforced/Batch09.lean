import FivePointMonotone.Solutions.Orders.B02.Reinforced

namespace FivePointMonotone.Solutions.Orders.Batches.Reinforced
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case replay09_3 from batch09Witnesses 3 bits 128 axes [110] claims 1 cuts [142, 241, 337, 593]
geometric_case replay09_4 from batch09Witnesses 4 bits 157 axes [100] claims 1 cuts [141, 241, 513]
geometric_case replay09_5 from batch09Witnesses 5 bits 68 axes [119] claims 1 cuts [143, 236, 369, 494]
geometric_case replay09_6 from batch09Witnesses 6 bits 84 axes [118] claims 1 cuts [144, 243, 460, 477]
geometric_case replay09_7 from batch09Witnesses 7 bits 148 axes [100] claims 1 cuts [151, 251, 371, 552]
geometric_case replay09_9 from batch09Witnesses 9 bits 73 axes [110] claims 1 cuts [145, 234, 430]
geometric_case replay09_10 from batch09Witnesses 10 bits 115 axes [100] claims 1 cuts [143, 241, 484]
geometric_case replay09_11 from batch09Witnesses 11 bits 148 axes [100] claims 1 cuts [155, 247, 475]
geometric_case replay09_12 from batch09Witnesses 12 bits 118 axes [100] claims 1 cuts [154, 249, 467]
geometric_case replay09_13 from batch09Witnesses 13 bits 115 axes [100] claims 1 cuts [158, 240, 452]
geometric_case replay09_14 from batch09Witnesses 14 bits 119 axes [100] claims 1 cuts [154, 249, 446]
geometric_case replay09_15 from batch09Witnesses 15 bits 84 axes [100] claims 1 cuts [157, 245, 441]
geometric_case replay09_16 from batch09Witnesses 16 bits 110 axes [100] claims 1 cuts [141, 240, 433]
geometric_case replay09_19 from batch09Witnesses 19 bits 108 axes [91] claims 1 cuts [146, 237, 410]
geometric_case replay09_21 from batch09Witnesses 21 bits 65 axes [100] claims 1 cuts [145, 241, 393]
geometric_case replay09_25 from batch09Witnesses 25 bits 94 axes [27] claims 1 cuts [106, 167, 289]
geometric_case replay09_27 from batch09Witnesses 27 bits 77 axes [100] claims 1 cuts [127, 206, 332]
geometric_case replay09_29 from batch09Witnesses 29 bits 104 axes [90] claims 1 cuts [146, 235, 392]
geometric_case replay09_35 from batch09Witnesses 35 bits 53 axes [90] claims 1 cuts [155, 352]
geometric_case replay09_49 from batch09Witnesses 49 bits 60 axes [24] claims 1 cuts [86, 183]
geometric_case replay09_57 from batch09Witnesses 57 bits 55 axes [90] claims 1 cuts [129, 241]
geometric_case replay09_84 from batch09Witnesses 84 bits 47 axes [90] claims 1 cuts []

theorem part09 : Part batch09Witnesses 22 := by
  have items : selected batch09Witnesses = [
      batch09Witnesses[3]!, batch09Witnesses[4]!, batch09Witnesses[5]!, batch09Witnesses[6]!,
      batch09Witnesses[7]!, batch09Witnesses[9]!, batch09Witnesses[10]!, batch09Witnesses[11]!,
      batch09Witnesses[12]!, batch09Witnesses[13]!, batch09Witnesses[14]!, batch09Witnesses[15]!,
      batch09Witnesses[16]!, batch09Witnesses[19]!, batch09Witnesses[21]!, batch09Witnesses[25]!,
      batch09Witnesses[27]!, batch09Witnesses[29]!, batch09Witnesses[35]!, batch09Witnesses[49]!,
      batch09Witnesses[57]!, batch09Witnesses[84]!] := by rfl
  unfold Part
  rw [items]
  refine ⟨by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by decide +kernel, replay09_3⟩, ⟨by decide +kernel, replay09_4⟩,
      ⟨by decide +kernel, replay09_5⟩, ⟨by decide +kernel, replay09_6⟩,
      ⟨by decide +kernel, replay09_7⟩, ⟨by decide +kernel, replay09_9⟩,
      ⟨by decide +kernel, replay09_10⟩, ⟨by decide +kernel, replay09_11⟩,
      ⟨by decide +kernel, replay09_12⟩, ⟨by decide +kernel, replay09_13⟩,
      ⟨by decide +kernel, replay09_14⟩, ⟨by decide +kernel, replay09_15⟩,
      ⟨by decide +kernel, replay09_16⟩, ⟨by decide +kernel, replay09_19⟩,
      ⟨by decide +kernel, replay09_21⟩, ⟨by decide +kernel, replay09_25⟩,
      ⟨by decide +kernel, replay09_27⟩, ⟨by decide +kernel, replay09_29⟩,
      ⟨by decide +kernel, replay09_35⟩, ⟨by decide +kernel, replay09_49⟩,
      ⟨by decide +kernel, replay09_57⟩, ⟨by decide +kernel, replay09_84⟩⟩

end FivePointMonotone.Solutions.Orders.Batches.Reinforced

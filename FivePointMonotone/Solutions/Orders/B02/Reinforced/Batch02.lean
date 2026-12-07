import FivePointMonotone.Solutions.Orders.B02.Reinforced

namespace FivePointMonotone.Solutions.Orders.Batches.Reinforced
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case replay02_1 from batch02Witnesses 1 bits 195 axes [110] claims 1 cuts [122, 205, 277, 510]
geometric_case replay02_3 from batch02Witnesses 3 bits 118 axes [110] claims 1 cuts [142, 244, 427, 533]
geometric_case replay02_4 from batch02Witnesses 4 bits 117 axes [110] claims 1 cuts [146, 239, 503]
geometric_case replay02_5 from batch02Witnesses 5 bits 138 axes [110] claims 1 cuts [142, 229, 484]
geometric_case replay02_6 from batch02Witnesses 6 bits 123 axes [117] claims 1 cuts [145, 234, 454]
geometric_case replay02_7 from batch02Witnesses 7 bits 74 axes [119] claims 1 cuts [146, 239, 446]
geometric_case replay02_8 from batch02Witnesses 8 bits 54 axes [130] claims 1 cuts [138, 227, 420]
geometric_case replay02_9 from batch02Witnesses 9 bits 151 axes [90] claims 1 cuts [150, 243, 493]
geometric_case replay02_11 from batch02Witnesses 11 bits 132 axes [100] claims 1 cuts [155, 240, 467]
geometric_case replay02_12 from batch02Witnesses 12 bits 112 axes [100] claims 1 cuts [145, 247, 452]
geometric_case replay02_13 from batch02Witnesses 13 bits 104 axes [100] claims 1 cuts [141, 224, 446]
geometric_case replay02_14 from batch02Witnesses 14 bits 130 axes [100] claims 1 cuts [154, 234, 442]
geometric_case replay02_16 from batch02Witnesses 16 bits 121 axes [100] claims 1 cuts [148, 225, 426]
geometric_case replay02_17 from batch02Witnesses 17 bits 123 axes [90] claims 1 cuts [145, 243, 415]
geometric_case replay02_21 from batch02Witnesses 21 bits 82 axes [100] claims 1 cuts [145, 236, 379]
geometric_case replay02_35 from batch02Witnesses 35 bits 91 axes [104] claims 1 cuts [101, 232]
geometric_case replay02_39 from batch02Witnesses 39 bits 55 axes [90] claims 1 cuts [144, 324]
geometric_case replay02_51 from batch02Witnesses 51 bits 68 axes [54] claims 1 cuts [93, 174]
geometric_case replay02_69 from batch02Witnesses 69 bits 28 axes [100] claims 1 cuts []

theorem part02 : Part batch02Witnesses 19 := by
  have items : selected batch02Witnesses = [
      batch02Witnesses[1]!, batch02Witnesses[3]!, batch02Witnesses[4]!, batch02Witnesses[5]!,
      batch02Witnesses[6]!, batch02Witnesses[7]!, batch02Witnesses[8]!, batch02Witnesses[9]!,
      batch02Witnesses[11]!, batch02Witnesses[12]!, batch02Witnesses[13]!, batch02Witnesses[14]!,
      batch02Witnesses[16]!, batch02Witnesses[17]!, batch02Witnesses[21]!, batch02Witnesses[35]!,
      batch02Witnesses[39]!, batch02Witnesses[51]!, batch02Witnesses[69]!] := by rfl
  unfold Part
  rw [items]
  refine ⟨by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by decide +kernel, replay02_1⟩, ⟨by decide +kernel, replay02_3⟩,
      ⟨by decide +kernel, replay02_4⟩, ⟨by decide +kernel, replay02_5⟩,
      ⟨by decide +kernel, replay02_6⟩, ⟨by decide +kernel, replay02_7⟩,
      ⟨by decide +kernel, replay02_8⟩, ⟨by decide +kernel, replay02_9⟩,
      ⟨by decide +kernel, replay02_11⟩, ⟨by decide +kernel, replay02_12⟩,
      ⟨by decide +kernel, replay02_13⟩, ⟨by decide +kernel, replay02_14⟩,
      ⟨by decide +kernel, replay02_16⟩, ⟨by decide +kernel, replay02_17⟩,
      ⟨by decide +kernel, replay02_21⟩, ⟨by decide +kernel, replay02_35⟩,
      ⟨by decide +kernel, replay02_39⟩, ⟨by decide +kernel, replay02_51⟩,
      ⟨by decide +kernel, replay02_69⟩⟩

end FivePointMonotone.Solutions.Orders.Batches.Reinforced

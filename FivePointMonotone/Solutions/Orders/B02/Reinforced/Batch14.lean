import FivePointMonotone.Solutions.Orders.B02.Reinforced

namespace FivePointMonotone.Solutions.Orders.Batches.Reinforced
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case replay14_5 from batch14Witnesses 5 bits 137 axes [110] claims 1 cuts [140, 228, 483, 496]
geometric_case replay14_6 from batch14Witnesses 6 bits 104 axes [110] claims 1 cuts [143, 229, 478]
geometric_case replay14_7 from batch14Witnesses 7 bits 97 axes [117] claims 1 cuts [143, 232, 438, 466]
geometric_case replay14_8 from batch14Witnesses 8 bits 109 axes [110] claims 1 cuts [144, 230, 436]
geometric_case replay14_9 from batch14Witnesses 9 bits 83 axes [117] claims 1 cuts [144, 226, 424]
geometric_case replay14_10 from batch14Witnesses 10 bits 113 axes [100] claims 1 cuts [157, 243, 489]
geometric_case replay14_12 from batch14Witnesses 12 bits 139 axes [100] claims 1 cuts [153, 245, 465]
geometric_case replay14_13 from batch14Witnesses 13 bits 107 axes [100] claims 1 cuts [143, 236, 455]
geometric_case replay14_14 from batch14Witnesses 14 bits 130 axes [100] claims 1 cuts [147, 238, 445]
geometric_case replay14_15 from batch14Witnesses 15 bits 101 axes [100] claims 1 cuts [149, 247, 438]
geometric_case replay14_16 from batch14Witnesses 16 bits 125 axes [100] claims 1 cuts [139, 230, 435]
geometric_case replay14_17 from batch14Witnesses 17 bits 111 axes [100] claims 1 cuts [150, 247, 426]
geometric_case replay14_18 from batch14Witnesses 18 bits 95 axes [100] claims 1 cuts [144, 236, 416]
geometric_case replay14_19 from batch14Witnesses 19 bits 70 axes [100] claims 1 cuts [147, 236, 406]
geometric_case replay14_20 from batch14Witnesses 20 bits 52 axes [120] claims 1 cuts [133, 210, 330]
geometric_case replay14_26 from batch14Witnesses 26 bits 41 axes [100] claims 1 cuts [139, 222, 341]
geometric_case replay14_29 from batch14Witnesses 29 bits 106 axes [90] claims 1 cuts [149, 235, 395]
geometric_case replay14_39 from batch14Witnesses 39 bits 82 axes [90] claims 1 cuts [146, 328]

theorem part14 : Part batch14Witnesses 18 := by
  have items : selected batch14Witnesses = [
      batch14Witnesses[5]!, batch14Witnesses[6]!, batch14Witnesses[7]!, batch14Witnesses[8]!,
      batch14Witnesses[9]!, batch14Witnesses[10]!, batch14Witnesses[12]!, batch14Witnesses[13]!,
      batch14Witnesses[14]!, batch14Witnesses[15]!, batch14Witnesses[16]!, batch14Witnesses[17]!,
      batch14Witnesses[18]!, batch14Witnesses[19]!, batch14Witnesses[20]!, batch14Witnesses[26]!,
      batch14Witnesses[29]!, batch14Witnesses[39]!] := by rfl
  unfold Part
  rw [items]
  refine ⟨by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by decide +kernel, replay14_5⟩, ⟨by decide +kernel, replay14_6⟩,
      ⟨by decide +kernel, replay14_7⟩, ⟨by decide +kernel, replay14_8⟩,
      ⟨by decide +kernel, replay14_9⟩, ⟨by decide +kernel, replay14_10⟩,
      ⟨by decide +kernel, replay14_12⟩, ⟨by decide +kernel, replay14_13⟩,
      ⟨by decide +kernel, replay14_14⟩, ⟨by decide +kernel, replay14_15⟩,
      ⟨by decide +kernel, replay14_16⟩, ⟨by decide +kernel, replay14_17⟩,
      ⟨by decide +kernel, replay14_18⟩, ⟨by decide +kernel, replay14_19⟩,
      ⟨by decide +kernel, replay14_20⟩, ⟨by decide +kernel, replay14_26⟩,
      ⟨by decide +kernel, replay14_29⟩, ⟨by decide +kernel, replay14_39⟩⟩

end FivePointMonotone.Solutions.Orders.Batches.Reinforced

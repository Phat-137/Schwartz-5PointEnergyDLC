import FivePointMonotone.Solutions.Orders.B02.Reinforced

namespace FivePointMonotone.Solutions.Orders.Batches.Reinforced
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case replay11_2 from batch11Witnesses 2 bits 115 axes [110] claims 1 cuts [123, 200, 370, 447]
geometric_case replay11_3 from batch11Witnesses 3 bits 162 axes [110] claims 1 cuts [142, 246, 335, 610]
geometric_case replay11_4 from batch11Witnesses 4 bits 165 axes [110] claims 1 cuts [144, 239, 460, 523]
geometric_case replay11_5 from batch11Witnesses 5 bits 144 axes [110] claims 1 cuts [146, 232, 497]
geometric_case replay11_6 from batch11Witnesses 6 bits 114 axes [118] claims 1 cuts [143, 249, 479]
geometric_case replay11_7 from batch11Witnesses 7 bits 126 axes [101] claims 1 cuts [141, 233, 466]
geometric_case replay11_8 from batch11Witnesses 8 bits 101 axes [110] claims 1 cuts [145, 230, 436]
geometric_case replay11_9 from batch11Witnesses 9 bits 72 axes [117] claims 1 cuts [141, 217, 424]
geometric_case replay11_10 from batch11Witnesses 10 bits 112 axes [100] claims 1 cuts [163, 248, 489]
geometric_case replay11_11 from batch11Witnesses 11 bits 146 axes [100] claims 1 cuts [155, 245, 476]
geometric_case replay11_12 from batch11Witnesses 12 bits 124 axes [100] claims 1 cuts [145, 241, 467]
geometric_case replay11_14 from batch11Witnesses 14 bits 99 axes [118] claims 1 cuts [132, 213, 367]
geometric_case replay11_15 from batch11Witnesses 15 bits 110 axes [100] claims 1 cuts [146, 232, 442]
geometric_case replay11_16 from batch11Witnesses 16 bits 103 axes [100] claims 1 cuts [147, 243, 433]
geometric_case replay11_17 from batch11Witnesses 17 bits 91 axes [110] claims 1 cuts [145, 243, 423]
geometric_case replay11_21 from batch11Witnesses 21 bits 63 axes [100] claims 1 cuts [146, 245, 390]
geometric_case replay11_22 from batch11Witnesses 22 bits 97 axes [100] claims 1 cuts [133, 225, 381]
geometric_case replay11_30 from batch11Witnesses 30 bits 101 axes [90] claims 1 cuts [146, 224, 389]
geometric_case replay11_32 from batch11Witnesses 32 bits 79 axes [90] claims 1 cuts [156, 264, 375]
geometric_case replay11_69 from batch11Witnesses 69 bits 36 axes [100] claims 1 cuts []

theorem part11 : Part batch11Witnesses 20 := by
  have items : selected batch11Witnesses = [
      batch11Witnesses[2]!, batch11Witnesses[3]!, batch11Witnesses[4]!, batch11Witnesses[5]!,
      batch11Witnesses[6]!, batch11Witnesses[7]!, batch11Witnesses[8]!, batch11Witnesses[9]!,
      batch11Witnesses[10]!, batch11Witnesses[11]!, batch11Witnesses[12]!, batch11Witnesses[14]!,
      batch11Witnesses[15]!, batch11Witnesses[16]!, batch11Witnesses[17]!, batch11Witnesses[21]!,
      batch11Witnesses[22]!, batch11Witnesses[30]!, batch11Witnesses[32]!, batch11Witnesses[69]!] := by rfl
  unfold Part
  rw [items]
  refine ⟨by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by decide +kernel, replay11_2⟩, ⟨by decide +kernel, replay11_3⟩,
      ⟨by decide +kernel, replay11_4⟩, ⟨by decide +kernel, replay11_5⟩,
      ⟨by decide +kernel, replay11_6⟩, ⟨by decide +kernel, replay11_7⟩,
      ⟨by decide +kernel, replay11_8⟩, ⟨by decide +kernel, replay11_9⟩,
      ⟨by decide +kernel, replay11_10⟩, ⟨by decide +kernel, replay11_11⟩,
      ⟨by decide +kernel, replay11_12⟩, ⟨by decide +kernel, replay11_14⟩,
      ⟨by decide +kernel, replay11_15⟩, ⟨by decide +kernel, replay11_16⟩,
      ⟨by decide +kernel, replay11_17⟩, ⟨by decide +kernel, replay11_21⟩,
      ⟨by decide +kernel, replay11_22⟩, ⟨by decide +kernel, replay11_30⟩,
      ⟨by decide +kernel, replay11_32⟩, ⟨by decide +kernel, replay11_69⟩⟩

end FivePointMonotone.Solutions.Orders.Batches.Reinforced

import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain13_31 from batch13Witnesses 31 axes [109] claims 1 cuts [57, 114, 150, 189, 228, 256, 257]
plain_case plain13_51 from batch13Witnesses 51 axes [104] claims 1 cuts [55, 96, 135, 160, 177]
plain_case plain13_63 from batch13Witnesses 63 axes [111] claims 1 cuts [57, 105, 149, 178]
plain_case plain13_65 from batch13Witnesses 65 axes [90] claims 2 cuts [64, 104, 144, 173]
plain_case plain13_66 from batch13Witnesses 66 axes [100] claims 2 cuts [66, 122, 161, 210, 213]
plain_case plain13_69 from batch13Witnesses 69 axes [91] claims 1 cuts [56, 101, 145, 165]
plain_case plain13_74 from batch13Witnesses 74 axes [200] claims 3 cuts [54, 90, 114, 125]
plain_case plain13_80 from batch13Witnesses 80 axes [90] claims 1 cuts [62, 97, 132, 137]
plain_case plain13_81 from batch13Witnesses 81 axes [90] claims 3 cuts [60, 97, 132, 133]
plain_case plain13_82 from batch13Witnesses 82 axes [101] claims 1 cuts [53, 77, 94, 108]
plain_case plain13_85 from batch13Witnesses 85 axes [90] claims 1 cuts [56, 98, 120]
plain_case plain13_91 from batch13Witnesses 91 axes [90] claims 1 cuts [49, 83, 97]
plain_case plain13_92 from batch13Witnesses 92 axes [112] claims 6 cuts [49, 94, 95]
plain_case plain13_93 from batch13Witnesses 93 axes [18] claims 1 cuts [52, 78, 92]
plain_case plain13_94 from batch13Witnesses 94 axes [20] claims 1 cuts [44, 67, 87]
plain_case plain13_95 from batch13Witnesses 95 axes [100] claims 1 cuts [45, 68]
plain_case plain13_96 from batch13Witnesses 96 axes [70] claims 1 cuts [68, 105, 126]
plain_case plain13_97 from batch13Witnesses 97 axes [80] claims 1 cuts [48, 74, 85]
plain_case plain13_98 from batch13Witnesses 98 axes [90] claims 2 cuts []
plain_case plain13_99 from batch13Witnesses 99 axes [135] claims 1 cuts [40, 58]
plain_case plain13_100 from batch13Witnesses 100 axes [90] claims 1 cuts []
plain_case plain13_101 from batch13Witnesses 101 axes [80] claims 2 cuts []
plain_case plain13_102 from batch13Witnesses 102 axes [235] claims 4 cuts []
plain_case plain13_103 from batch13Witnesses 103 axes [200] claims 4 cuts []
plain_case plain13_104 from batch13Witnesses 104 axes [110] claims 1 cuts []
plain_case plain13_105 from batch13Witnesses 105 axes [80] claims 1 cuts []
plain_case plain13_106 from batch13Witnesses 106 axes [110] claims 2 cuts []
plain_case plain13_107 from batch13Witnesses 107 axes [82] claims 1 cuts []
plain_case plain13_108 from batch13Witnesses 108 axes [100] claims 2 cuts []
plain_case plain13_110 from batch13Witnesses 110 axes [130] claims 1 cuts []
plain_case plain13_111 from batch13Witnesses 111 axes [180] claims 1 cuts []
plain_case plain13_112 from batch13Witnesses 112 axes [239] claims 2 cuts []
plain_case plain13_113 from batch13Witnesses 113 axes [146] claims 1 cuts []
plain_case plain13_114 from batch13Witnesses 114 axes [130] claims 1 cuts []
plain_case plain13_115 from batch13Witnesses 115 axes [110] claims 1 cuts []
plain_case plain13_116 from batch13Witnesses 116 axes [212] claims 1 cuts []
plain_case plain13_117 from batch13Witnesses 117 axes [110] claims 1 cuts []

theorem part13 : Part batch13Witnesses 37 59 := by
  have list : selected batch13Witnesses = [
      batch13Witnesses[31]!, batch13Witnesses[51]!, batch13Witnesses[63]!, batch13Witnesses[65]!,
      batch13Witnesses[66]!, batch13Witnesses[69]!, batch13Witnesses[74]!, batch13Witnesses[80]!,
      batch13Witnesses[81]!, batch13Witnesses[82]!, batch13Witnesses[85]!, batch13Witnesses[91]!,
      batch13Witnesses[92]!, batch13Witnesses[93]!, batch13Witnesses[94]!, batch13Witnesses[95]!,
      batch13Witnesses[96]!, batch13Witnesses[97]!, batch13Witnesses[98]!, batch13Witnesses[99]!,
      batch13Witnesses[100]!, batch13Witnesses[101]!, batch13Witnesses[102]!, batch13Witnesses[103]!,
      batch13Witnesses[104]!, batch13Witnesses[105]!, batch13Witnesses[106]!, batch13Witnesses[107]!,
      batch13Witnesses[108]!, batch13Witnesses[110]!, batch13Witnesses[111]!, batch13Witnesses[112]!,
      batch13Witnesses[113]!, batch13Witnesses[114]!, batch13Witnesses[115]!, batch13Witnesses[116]!,
      batch13Witnesses[117]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨plain13_31, plain13_51, plain13_63, plain13_65, plain13_66, plain13_69,
      plain13_74, plain13_80, plain13_81, plain13_82, plain13_85, plain13_91,
      plain13_92, plain13_93, plain13_94, plain13_95, plain13_96, plain13_97,
      plain13_98, plain13_99, plain13_100, plain13_101, plain13_102, plain13_103,
      plain13_104, plain13_105, plain13_106, plain13_107, plain13_108, plain13_110,
      plain13_111, plain13_112, plain13_113, plain13_114, plain13_115, plain13_116,
      plain13_117⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast

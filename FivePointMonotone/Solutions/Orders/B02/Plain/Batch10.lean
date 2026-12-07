import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain10_33 from batch10Witnesses 33 axes [490, 200, 224, 254, 330] claims 637 cuts [39, 61, 79, 89]
plain_case plain10_46 from batch10Witnesses 46 axes [101] claims 2 cuts [53, 98, 141, 174, 195]
plain_case plain10_56 from batch10Witnesses 56 axes [232] claims 5 cuts [54, 91, 136, 163]
plain_case plain10_64 from batch10Witnesses 64 axes [100] claims 1 cuts [54, 94, 135, 146]
plain_case plain10_65 from batch10Witnesses 65 axes [80] claims 1 cuts [70, 133, 185, 214]
plain_case plain10_72 from batch10Witnesses 72 axes [90] claims 1 cuts [59, 97, 129, 155, 156]
plain_case plain10_74 from batch10Witnesses 74 axes [90] claims 2 cuts [59, 102, 144, 151]
plain_case plain10_76 from batch10Witnesses 76 axes [100] claims 1 cuts [51, 87, 111, 120]
plain_case plain10_80 from batch10Witnesses 80 axes [100] claims 2 cuts [54, 93, 112]
plain_case plain10_83 from batch10Witnesses 83 axes [104] claims 1 cuts [48, 70, 88, 105]
plain_case plain10_87 from batch10Witnesses 87 axes [80] claims 1 cuts [67, 97, 130, 139]
plain_case plain10_90 from batch10Witnesses 90 axes [90] claims 1 cuts [52, 86, 104]
plain_case plain10_91 from batch10Witnesses 91 axes [100] claims 1 cuts [51, 80]
plain_case plain10_92 from batch10Witnesses 92 axes [97] claims 2 cuts [48, 73, 91, 95]
plain_case plain10_93 from batch10Witnesses 93 axes [97] claims 1 cuts [45, 68, 90, 92]
plain_case plain10_94 from batch10Witnesses 94 axes [97] claims 1 cuts [44, 73, 86]
plain_case plain10_95 from batch10Witnesses 95 axes [99] claims 1 cuts [46, 74, 84]
plain_case plain10_96 from batch10Witnesses 96 axes [135] claims 2 cuts [43, 76]
plain_case plain10_97 from batch10Witnesses 97 axes [97] claims 1 cuts [58, 85, 90]
plain_case plain10_98 from batch10Witnesses 98 axes [490] claims 27 cuts []
plain_case plain10_99 from batch10Witnesses 99 axes [90] claims 1 cuts []
plain_case plain10_100 from batch10Witnesses 100 axes [120] claims 1 cuts []
plain_case plain10_101 from batch10Witnesses 101 axes [235] claims 5 cuts []
plain_case plain10_102 from batch10Witnesses 102 axes [110] claims 2 cuts []
plain_case plain10_103 from batch10Witnesses 103 axes [80] claims 1 cuts []
plain_case plain10_104 from batch10Witnesses 104 axes [110] claims 1 cuts []
plain_case plain10_105 from batch10Witnesses 105 axes [110] claims 2 cuts []
plain_case plain10_106 from batch10Witnesses 106 axes [80] claims 1 cuts []
plain_case plain10_107 from batch10Witnesses 107 axes [145] claims 1 cuts []
plain_case plain10_108 from batch10Witnesses 108 axes [123] claims 1 cuts []
plain_case plain10_109 from batch10Witnesses 109 axes [259] claims 2 cuts []
plain_case plain10_110 from batch10Witnesses 110 axes [160] claims 1 cuts []
plain_case plain10_111 from batch10Witnesses 111 axes [130] claims 1 cuts []
plain_case plain10_112 from batch10Witnesses 112 axes [81] claims 1 cuts []
plain_case plain10_113 from batch10Witnesses 113 axes [140] claims 1 cuts []
plain_case plain10_115 from batch10Witnesses 115 axes [120] claims 1 cuts []
plain_case plain10_116 from batch10Witnesses 116 axes [192] claims 1 cuts []
plain_case plain10_117 from batch10Witnesses 117 axes [90] claims 1 cuts []

theorem part10 : Part batch10Witnesses 38 716 := by
  have list : selected batch10Witnesses = [
      batch10Witnesses[33]!, batch10Witnesses[46]!, batch10Witnesses[56]!, batch10Witnesses[64]!,
      batch10Witnesses[65]!, batch10Witnesses[72]!, batch10Witnesses[74]!, batch10Witnesses[76]!,
      batch10Witnesses[80]!, batch10Witnesses[83]!, batch10Witnesses[87]!, batch10Witnesses[90]!,
      batch10Witnesses[91]!, batch10Witnesses[92]!, batch10Witnesses[93]!, batch10Witnesses[94]!,
      batch10Witnesses[95]!, batch10Witnesses[96]!, batch10Witnesses[97]!, batch10Witnesses[98]!,
      batch10Witnesses[99]!, batch10Witnesses[100]!, batch10Witnesses[101]!, batch10Witnesses[102]!,
      batch10Witnesses[103]!, batch10Witnesses[104]!, batch10Witnesses[105]!, batch10Witnesses[106]!,
      batch10Witnesses[107]!, batch10Witnesses[108]!, batch10Witnesses[109]!, batch10Witnesses[110]!,
      batch10Witnesses[111]!, batch10Witnesses[112]!, batch10Witnesses[113]!, batch10Witnesses[115]!,
      batch10Witnesses[116]!, batch10Witnesses[117]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨plain10_33, plain10_46, plain10_56, plain10_64, plain10_65, plain10_72,
      plain10_74, plain10_76, plain10_80, plain10_83, plain10_87, plain10_90,
      plain10_91, plain10_92, plain10_93, plain10_94, plain10_95, plain10_96,
      plain10_97, plain10_98, plain10_99, plain10_100, plain10_101, plain10_102,
      plain10_103, plain10_104, plain10_105, plain10_106, plain10_107, plain10_108,
      plain10_109, plain10_110, plain10_111, plain10_112, plain10_113, plain10_115,
      plain10_116, plain10_117⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast

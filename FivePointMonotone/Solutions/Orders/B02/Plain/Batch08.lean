import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain08_37 from batch08Witnesses 37 axes [104] claims 1 cuts [56, 111, 140, 178, 215, 228]
plain_case plain08_38 from batch08Witnesses 38 axes [231] claims 6 cuts [56, 111, 141, 183, 214, 223]
plain_case plain08_55 from batch08Witnesses 55 axes [100] claims 1 cuts [55, 104, 140, 165, 166]
plain_case plain08_56 from batch08Witnesses 56 axes [90] claims 2 cuts [58, 107, 162, 196]
plain_case plain08_61 from batch08Witnesses 61 axes [90] claims 3 cuts [62, 107, 146, 183]
plain_case plain08_63 from batch08Witnesses 63 axes [100] claims 1 cuts [57, 96, 134, 148]
plain_case plain08_77 from batch08Witnesses 77 axes [90] claims 1 cuts [62, 107, 141, 143]
plain_case plain08_79 from batch08Witnesses 79 axes [94] claims 1 cuts [62, 95, 133, 139]
plain_case plain08_85 from batch08Witnesses 85 axes [90] claims 1 cuts [53, 91, 119]
plain_case plain08_86 from batch08Witnesses 86 axes [100] claims 1 cuts [46, 90, 95]
plain_case plain08_87 from batch08Witnesses 87 axes [90] claims 1 cuts [58, 95, 113]
plain_case plain08_89 from batch08Witnesses 89 axes [84] claims 1 cuts [67, 104, 131]
plain_case plain08_90 from batch08Witnesses 90 axes [118] claims 2 cuts [49, 75, 83]
plain_case plain08_91 from batch08Witnesses 91 axes [99] claims 1 cuts [48, 71, 96, 99]
plain_case plain08_92 from batch08Witnesses 92 axes [180] claims 3 cuts [49, 92, 94]
plain_case plain08_93 from batch08Witnesses 93 axes [100] claims 1 cuts [44, 75, 77]
plain_case plain08_94 from batch08Witnesses 94 axes [80] claims 1 cuts [53, 94, 106]
plain_case plain08_95 from batch08Witnesses 95 axes [80] claims 3 cuts [53, 95, 102]
plain_case plain08_96 from batch08Witnesses 96 axes [100] claims 1 cuts [57, 100]
plain_case plain08_97 from batch08Witnesses 97 axes [17] claims 1 cuts [51, 83, 85]
plain_case plain08_98 from batch08Witnesses 98 axes [134] claims 1 cuts []
plain_case plain08_99 from batch08Witnesses 99 axes [84] claims 1 cuts []
plain_case plain08_100 from batch08Witnesses 100 axes [40] claims 1 cuts [51, 78]
plain_case plain08_101 from batch08Witnesses 101 axes [80] claims 2 cuts []
plain_case plain08_102 from batch08Witnesses 102 axes [120] claims 2 cuts []
plain_case plain08_103 from batch08Witnesses 103 axes [115] claims 1 cuts []
plain_case plain08_104 from batch08Witnesses 104 axes [80] claims 1 cuts []
plain_case plain08_106 from batch08Witnesses 106 axes [110] claims 1 cuts []
plain_case plain08_107 from batch08Witnesses 107 axes [80] claims 1 cuts []
plain_case plain08_109 from batch08Witnesses 109 axes [135] claims 1 cuts []
plain_case plain08_110 from batch08Witnesses 110 axes [140] claims 2 cuts []
plain_case plain08_111 from batch08Witnesses 111 axes [145] claims 1 cuts []
plain_case plain08_112 from batch08Witnesses 112 axes [239] claims 1 cuts []
plain_case plain08_113 from batch08Witnesses 113 axes [150] claims 1 cuts []
plain_case plain08_114 from batch08Witnesses 114 axes [130] claims 3 cuts []
plain_case plain08_115 from batch08Witnesses 115 axes [120] claims 1 cuts []
plain_case plain08_116 from batch08Witnesses 116 axes [120] claims 2 cuts []

theorem part08 : Part batch08Witnesses 37 56 := by
  have list : selected batch08Witnesses = [
      batch08Witnesses[37]!, batch08Witnesses[38]!, batch08Witnesses[55]!, batch08Witnesses[56]!,
      batch08Witnesses[61]!, batch08Witnesses[63]!, batch08Witnesses[77]!, batch08Witnesses[79]!,
      batch08Witnesses[85]!, batch08Witnesses[86]!, batch08Witnesses[87]!, batch08Witnesses[89]!,
      batch08Witnesses[90]!, batch08Witnesses[91]!, batch08Witnesses[92]!, batch08Witnesses[93]!,
      batch08Witnesses[94]!, batch08Witnesses[95]!, batch08Witnesses[96]!, batch08Witnesses[97]!,
      batch08Witnesses[98]!, batch08Witnesses[99]!, batch08Witnesses[100]!, batch08Witnesses[101]!,
      batch08Witnesses[102]!, batch08Witnesses[103]!, batch08Witnesses[104]!, batch08Witnesses[106]!,
      batch08Witnesses[107]!, batch08Witnesses[109]!, batch08Witnesses[110]!, batch08Witnesses[111]!,
      batch08Witnesses[112]!, batch08Witnesses[113]!, batch08Witnesses[114]!, batch08Witnesses[115]!,
      batch08Witnesses[116]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨plain08_37, plain08_38, plain08_55, plain08_56, plain08_61, plain08_63,
      plain08_77, plain08_79, plain08_85, plain08_86, plain08_87, plain08_89,
      plain08_90, plain08_91, plain08_92, plain08_93, plain08_94, plain08_95,
      plain08_96, plain08_97, plain08_98, plain08_99, plain08_100, plain08_101,
      plain08_102, plain08_103, plain08_104, plain08_106, plain08_107, plain08_109,
      plain08_110, plain08_111, plain08_112, plain08_113, plain08_114, plain08_115,
      plain08_116⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast

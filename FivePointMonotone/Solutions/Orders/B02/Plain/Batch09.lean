import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain09_23 from batch09Witnesses 23 axes [433, 423, 413, 366] claims 135 cuts [36, 66, 93, 115]
plain_case plain09_51 from batch09Witnesses 51 axes [90] claims 2 cuts [62, 113, 154, 196, 215]
plain_case plain09_61 from batch09Witnesses 61 axes [100] claims 2 cuts [56, 90, 132, 151]
plain_case plain09_69 from batch09Witnesses 69 axes [90] claims 1 cuts [60, 107, 148, 165]
plain_case plain09_71 from batch09Witnesses 71 axes [100] claims 2 cuts [55, 89, 123, 130]
plain_case plain09_72 from batch09Witnesses 72 axes [90] claims 1 cuts [65, 107, 146, 157]
plain_case plain09_76 from batch09Witnesses 76 axes [90] claims 1 cuts [65, 103, 141, 146]
plain_case plain09_78 from batch09Witnesses 78 axes [101] claims 7 cuts [50, 76, 98, 116]
plain_case plain09_80 from batch09Witnesses 80 axes [90] claims 2 cuts [59, 105, 136]
plain_case plain09_88 from batch09Witnesses 88 axes [97] claims 2 cuts [48, 75, 103, 110]
plain_case plain09_89 from batch09Witnesses 89 axes [90] claims 1 cuts [50, 77, 104, 106]
plain_case plain09_91 from batch09Witnesses 91 axes [80] claims 1 cuts [64, 115, 123]
plain_case plain09_93 from batch09Witnesses 93 axes [90] claims 2 cuts [48, 83, 92]
plain_case plain09_95 from batch09Witnesses 95 axes [20] claims 1 cuts [56, 81, 101]
plain_case plain09_96 from batch09Witnesses 96 axes [100] claims 3 cuts [42, 63]
plain_case plain09_97 from batch09Witnesses 97 axes [131] claims 2 cuts []
plain_case plain09_98 from batch09Witnesses 98 axes [74] claims 1 cuts [73, 104]
plain_case plain09_99 from batch09Witnesses 99 axes [100] claims 1 cuts []
plain_case plain09_100 from batch09Witnesses 100 axes [91] claims 1 cuts []
plain_case plain09_101 from batch09Witnesses 101 axes [100] claims 1 cuts []
plain_case plain09_102 from batch09Witnesses 102 axes [115] claims 1 cuts []
plain_case plain09_103 from batch09Witnesses 103 axes [80] claims 1 cuts []
plain_case plain09_104 from batch09Witnesses 104 axes [120] claims 1 cuts []
plain_case plain09_105 from batch09Witnesses 105 axes [110] claims 1 cuts []
plain_case plain09_108 from batch09Witnesses 108 axes [135] claims 1 cuts []
plain_case plain09_109 from batch09Witnesses 109 axes [180] claims 1 cuts []
plain_case plain09_110 from batch09Witnesses 110 axes [160] claims 1 cuts []
plain_case plain09_111 from batch09Witnesses 111 axes [17] claims 1 cuts []
plain_case plain09_112 from batch09Witnesses 112 axes [135] claims 1 cuts []
plain_case plain09_113 from batch09Witnesses 113 axes [150] claims 2 cuts []
plain_case plain09_115 from batch09Witnesses 115 axes [71] claims 1 cuts []
plain_case plain09_116 from batch09Witnesses 116 axes [120] claims 1 cuts []

theorem part09 : Part batch09Witnesses 32 182 := by
  have list : selected batch09Witnesses = [
      batch09Witnesses[23]!, batch09Witnesses[51]!, batch09Witnesses[61]!, batch09Witnesses[69]!,
      batch09Witnesses[71]!, batch09Witnesses[72]!, batch09Witnesses[76]!, batch09Witnesses[78]!,
      batch09Witnesses[80]!, batch09Witnesses[88]!, batch09Witnesses[89]!, batch09Witnesses[91]!,
      batch09Witnesses[93]!, batch09Witnesses[95]!, batch09Witnesses[96]!, batch09Witnesses[97]!,
      batch09Witnesses[98]!, batch09Witnesses[99]!, batch09Witnesses[100]!, batch09Witnesses[101]!,
      batch09Witnesses[102]!, batch09Witnesses[103]!, batch09Witnesses[104]!, batch09Witnesses[105]!,
      batch09Witnesses[108]!, batch09Witnesses[109]!, batch09Witnesses[110]!, batch09Witnesses[111]!,
      batch09Witnesses[112]!, batch09Witnesses[113]!, batch09Witnesses[115]!, batch09Witnesses[116]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨plain09_23, plain09_51, plain09_61, plain09_69, plain09_71, plain09_72,
      plain09_76, plain09_78, plain09_80, plain09_88, plain09_89, plain09_91,
      plain09_93, plain09_95, plain09_96, plain09_97, plain09_98, plain09_99,
      plain09_100, plain09_101, plain09_102, plain09_103, plain09_104, plain09_105,
      plain09_108, plain09_109, plain09_110, plain09_111, plain09_112, plain09_113,
      plain09_115, plain09_116⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast

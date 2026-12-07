import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain11_36 from batch11Witnesses 36 axes [272] claims 6 cuts [54, 115, 155, 195, 222, 231]
plain_case plain11_56 from batch11Witnesses 56 axes [109] claims 1 cuts [61, 107, 162, 193, 197]
plain_case plain11_72 from batch11Witnesses 72 axes [200] claims 6 cuts [53, 83, 107, 129]
plain_case plain11_80 from batch11Witnesses 80 axes [80] claims 1 cuts [64, 117, 163, 168]
plain_case plain11_82 from batch11Witnesses 82 axes [100] claims 1 cuts [47, 86, 107]
plain_case plain11_83 from batch11Witnesses 83 axes [91] claims 2 cuts [55, 95, 126]
plain_case plain11_84 from batch11Witnesses 84 axes [90] claims 1 cuts [55, 83, 110, 125]
plain_case plain11_87 from batch11Witnesses 87 axes [107] claims 1 cuts [43, 63, 87, 93]
plain_case plain11_90 from batch11Witnesses 90 axes [101] claims 1 cuts [64, 109, 127]
plain_case plain11_91 from batch11Witnesses 91 axes [111] claims 1 cuts [53, 95, 97]
plain_case plain11_92 from batch11Witnesses 92 axes [80] claims 1 cuts [58, 107, 119]
plain_case plain11_93 from batch11Witnesses 93 axes [50] claims 1 cuts [56, 92, 112]
plain_case plain11_94 from batch11Witnesses 94 axes [80] claims 1 cuts [62, 104, 112]
plain_case plain11_95 from batch11Witnesses 95 axes [102] claims 1 cuts [54, 93, 100]
plain_case plain11_96 from batch11Witnesses 96 axes [80] claims 1 cuts [56, 91, 93]
plain_case plain11_97 from batch11Witnesses 97 axes [180] claims 4 cuts [44, 71]
plain_case plain11_98 from batch11Witnesses 98 axes [74] claims 1 cuts [58, 96, 104]
plain_case plain11_99 from batch11Witnesses 99 axes [101] claims 4 cuts []
plain_case plain11_100 from batch11Witnesses 100 axes [101] claims 2 cuts []
plain_case plain11_101 from batch11Witnesses 101 axes [120] claims 1 cuts []
plain_case plain11_102 from batch11Witnesses 102 axes [100] claims 1 cuts []
plain_case plain11_103 from batch11Witnesses 103 axes [90] claims 1 cuts []
plain_case plain11_105 from batch11Witnesses 105 axes [110] claims 1 cuts []
plain_case plain11_107 from batch11Witnesses 107 axes [100] claims 1 cuts []
plain_case plain11_108 from batch11Witnesses 108 axes [91] claims 1 cuts []
plain_case plain11_109 from batch11Witnesses 109 axes [130] claims 1 cuts []
plain_case plain11_110 from batch11Witnesses 110 axes [140] claims 2 cuts []
plain_case plain11_111 from batch11Witnesses 111 axes [94] claims 1 cuts []
plain_case plain11_112 from batch11Witnesses 112 axes [60] claims 1 cuts []
plain_case plain11_113 from batch11Witnesses 113 axes [81] claims 1 cuts []
plain_case plain11_114 from batch11Witnesses 114 axes [150] claims 1 cuts []
plain_case plain11_115 from batch11Witnesses 115 axes [130] claims 1 cuts []
plain_case plain11_116 from batch11Witnesses 116 axes [100] claims 1 cuts []

theorem part11 : Part batch11Witnesses 33 52 := by
  have list : selected batch11Witnesses = [
      batch11Witnesses[36]!, batch11Witnesses[56]!, batch11Witnesses[72]!, batch11Witnesses[80]!,
      batch11Witnesses[82]!, batch11Witnesses[83]!, batch11Witnesses[84]!, batch11Witnesses[87]!,
      batch11Witnesses[90]!, batch11Witnesses[91]!, batch11Witnesses[92]!, batch11Witnesses[93]!,
      batch11Witnesses[94]!, batch11Witnesses[95]!, batch11Witnesses[96]!, batch11Witnesses[97]!,
      batch11Witnesses[98]!, batch11Witnesses[99]!, batch11Witnesses[100]!, batch11Witnesses[101]!,
      batch11Witnesses[102]!, batch11Witnesses[103]!, batch11Witnesses[105]!, batch11Witnesses[107]!,
      batch11Witnesses[108]!, batch11Witnesses[109]!, batch11Witnesses[110]!, batch11Witnesses[111]!,
      batch11Witnesses[112]!, batch11Witnesses[113]!, batch11Witnesses[114]!, batch11Witnesses[115]!,
      batch11Witnesses[116]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨plain11_36, plain11_56, plain11_72, plain11_80, plain11_82, plain11_83,
      plain11_84, plain11_87, plain11_90, plain11_91, plain11_92, plain11_93,
      plain11_94, plain11_95, plain11_96, plain11_97, plain11_98, plain11_99,
      plain11_100, plain11_101, plain11_102, plain11_103, plain11_105, plain11_107,
      plain11_108, plain11_109, plain11_110, plain11_111, plain11_112, plain11_113,
      plain11_114, plain11_115, plain11_116⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast

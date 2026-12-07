import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain14_42 from batch14Witnesses 42 axes [100] claims 1 cuts [57, 102, 144, 184, 207]
plain_case plain14_58 from batch14Witnesses 58 axes [90] claims 2 cuts [62, 114, 160, 192]
plain_case plain14_60 from batch14Witnesses 60 axes [91] claims 1 cuts [57, 107, 146, 183, 185]
plain_case plain14_67 from batch14Witnesses 67 axes [90] claims 1 cuts [60, 103, 147, 169]
plain_case plain14_70 from batch14Witnesses 70 axes [100] claims 1 cuts [55, 87, 123, 132]
plain_case plain14_76 from batch14Witnesses 76 axes [117] claims 1 cuts [54, 86, 107, 120]
plain_case plain14_80 from batch14Witnesses 80 axes [80] claims 3 cuts [64, 107, 150, 169]
plain_case plain14_82 from batch14Witnesses 82 axes [107] claims 2 cuts [51, 73, 94, 109]
plain_case plain14_87 from batch14Witnesses 87 axes [121] claims 1 cuts [48, 77, 93]
plain_case plain14_88 from batch14Witnesses 88 axes [109] claims 1 cuts [45, 63, 84, 91]
plain_case plain14_89 from batch14Witnesses 89 axes [170] claims 140 cuts []
plain_case plain14_91 from batch14Witnesses 91 axes [100] claims 1 cuts [62, 108, 120]
plain_case plain14_93 from batch14Witnesses 93 axes [90] claims 2 cuts [47, 86, 91]
plain_case plain14_95 from batch14Witnesses 95 axes [90] claims 1 cuts [45, 80, 81]
plain_case plain14_96 from batch14Witnesses 96 axes [134] claims 1 cuts [48, 76]
plain_case plain14_97 from batch14Witnesses 97 axes [94] claims 1 cuts [51, 71]
plain_case plain14_98 from batch14Witnesses 98 axes [84] claims 1 cuts [60, 82]
plain_case plain14_99 from batch14Witnesses 99 axes [90] claims 1 cuts []
plain_case plain14_100 from batch14Witnesses 100 axes [90] claims 2 cuts []
plain_case plain14_101 from batch14Witnesses 101 axes [90] claims 2 cuts []
plain_case plain14_102 from batch14Witnesses 102 axes [92] claims 1 cuts []
plain_case plain14_103 from batch14Witnesses 103 axes [90] claims 2 cuts []
plain_case plain14_105 from batch14Witnesses 105 axes [110] claims 1 cuts []
plain_case plain14_107 from batch14Witnesses 107 axes [90] claims 2 cuts []
plain_case plain14_108 from batch14Witnesses 108 axes [115] claims 1 cuts []
plain_case plain14_109 from batch14Witnesses 109 axes [91] claims 1 cuts []
plain_case plain14_111 from batch14Witnesses 111 axes [130] claims 1 cuts []
plain_case plain14_113 from batch14Witnesses 113 axes [160] claims 1 cuts []
plain_case plain14_114 from batch14Witnesses 114 axes [160] claims 1 cuts []
plain_case plain14_115 from batch14Witnesses 115 axes [212] claims 2 cuts []
plain_case plain14_116 from batch14Witnesses 116 axes [103] claims 1 cuts []
plain_case plain14_117 from batch14Witnesses 117 axes [110] claims 1 cuts []

theorem part14 : Part batch14Witnesses 32 181 := by
  have list : selected batch14Witnesses = [
      batch14Witnesses[42]!, batch14Witnesses[58]!, batch14Witnesses[60]!, batch14Witnesses[67]!,
      batch14Witnesses[70]!, batch14Witnesses[76]!, batch14Witnesses[80]!, batch14Witnesses[82]!,
      batch14Witnesses[87]!, batch14Witnesses[88]!, batch14Witnesses[89]!, batch14Witnesses[91]!,
      batch14Witnesses[93]!, batch14Witnesses[95]!, batch14Witnesses[96]!, batch14Witnesses[97]!,
      batch14Witnesses[98]!, batch14Witnesses[99]!, batch14Witnesses[100]!, batch14Witnesses[101]!,
      batch14Witnesses[102]!, batch14Witnesses[103]!, batch14Witnesses[105]!, batch14Witnesses[107]!,
      batch14Witnesses[108]!, batch14Witnesses[109]!, batch14Witnesses[111]!, batch14Witnesses[113]!,
      batch14Witnesses[114]!, batch14Witnesses[115]!, batch14Witnesses[116]!, batch14Witnesses[117]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨plain14_42, plain14_58, plain14_60, plain14_67, plain14_70, plain14_76,
      plain14_80, plain14_82, plain14_87, plain14_88, plain14_89, plain14_91,
      plain14_93, plain14_95, plain14_96, plain14_97, plain14_98, plain14_99,
      plain14_100, plain14_101, plain14_102, plain14_103, plain14_105, plain14_107,
      plain14_108, plain14_109, plain14_111, plain14_113, plain14_114, plain14_115,
      plain14_116, plain14_117⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast

import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain12_51 from batch12Witnesses 51 axes [94] claims 1 cuts [63, 116, 153, 195, 213]
plain_case plain12_59 from batch12Witnesses 59 axes [231] claims 4 cuts [55, 100, 136, 157]
plain_case plain12_68 from batch12Witnesses 68 axes [131] claims 1 cuts [54, 92, 134, 138]
plain_case plain12_74 from batch12Witnesses 74 axes [90] claims 3 cuts [63, 97, 136, 151]
plain_case plain12_77 from batch12Witnesses 77 axes [90] claims 1 cuts [59, 95, 138, 144]
plain_case plain12_78 from batch12Witnesses 78 axes [110] claims 2 cuts [68, 122, 162, 172]
plain_case plain12_79 from batch12Witnesses 79 axes [90] claims 1 cuts [63, 101, 139]
plain_case plain12_80 from batch12Witnesses 80 axes [90] claims 1 cuts [60, 90, 133, 136]
plain_case plain12_82 from batch12Witnesses 82 axes [90] claims 2 cuts [58, 95, 132]
plain_case plain12_85 from batch12Witnesses 85 axes [90] claims 1 cuts [55, 79, 108, 117]
plain_case plain12_86 from batch12Witnesses 86 axes [80] claims 1 cuts [71, 112, 144]
plain_case plain12_87 from batch12Witnesses 87 axes [80] claims 1 cuts [70, 111, 139]
plain_case plain12_88 from batch12Witnesses 88 axes [144] claims 2 cuts [52, 81, 91]
plain_case plain12_91 from batch12Witnesses 91 axes [101] claims 2 cuts [59, 102, 122]
plain_case plain12_93 from batch12Witnesses 93 axes [74] claims 1 cuts [64, 116, 144]
plain_case plain12_94 from batch12Witnesses 94 axes [200] claims 14 cuts []
plain_case plain12_95 from batch12Witnesses 95 axes [80] claims 2 cuts [57, 100, 101]
plain_case plain12_96 from batch12Witnesses 96 axes [2600] claims 82 cuts [18, 22]
plain_case plain12_97 from batch12Witnesses 97 axes [100] claims 1 cuts [37, 57]
plain_case plain12_98 from batch12Witnesses 98 axes [19] claims 1 cuts [52, 79, 81]
plain_case plain12_99 from batch12Witnesses 99 axes [123] claims 1 cuts []
plain_case plain12_100 from batch12Witnesses 100 axes [90] claims 1 cuts []
plain_case plain12_101 from batch12Witnesses 101 axes [90] claims 1 cuts []
plain_case plain12_102 from batch12Witnesses 102 axes [70] claims 1 cuts []
plain_case plain12_103 from batch12Witnesses 103 axes [80] claims 2 cuts []
plain_case plain12_104 from batch12Witnesses 104 axes [80] claims 1 cuts []
plain_case plain12_105 from batch12Witnesses 105 axes [120] claims 2 cuts []
plain_case plain12_106 from batch12Witnesses 106 axes [130] claims 3 cuts []
plain_case plain12_107 from batch12Witnesses 107 axes [80] claims 1 cuts []
plain_case plain12_108 from batch12Witnesses 108 axes [130] claims 1 cuts []
plain_case plain12_109 from batch12Witnesses 109 axes [232] claims 1 cuts []
plain_case plain12_110 from batch12Witnesses 110 axes [90] claims 1 cuts []
plain_case plain12_111 from batch12Witnesses 111 axes [162] claims 2 cuts []
plain_case plain12_112 from batch12Witnesses 112 axes [120] claims 1 cuts []
plain_case plain12_113 from batch12Witnesses 113 axes [212] claims 1 cuts []
plain_case plain12_114 from batch12Witnesses 114 axes [150] claims 2 cuts []
plain_case plain12_115 from batch12Witnesses 115 axes [130] claims 2 cuts []
plain_case plain12_116 from batch12Witnesses 116 axes [140] claims 1 cuts []

theorem part12 : Part batch12Witnesses 38 149 := by
  have list : selected batch12Witnesses = [
      batch12Witnesses[51]!, batch12Witnesses[59]!, batch12Witnesses[68]!, batch12Witnesses[74]!,
      batch12Witnesses[77]!, batch12Witnesses[78]!, batch12Witnesses[79]!, batch12Witnesses[80]!,
      batch12Witnesses[82]!, batch12Witnesses[85]!, batch12Witnesses[86]!, batch12Witnesses[87]!,
      batch12Witnesses[88]!, batch12Witnesses[91]!, batch12Witnesses[93]!, batch12Witnesses[94]!,
      batch12Witnesses[95]!, batch12Witnesses[96]!, batch12Witnesses[97]!, batch12Witnesses[98]!,
      batch12Witnesses[99]!, batch12Witnesses[100]!, batch12Witnesses[101]!, batch12Witnesses[102]!,
      batch12Witnesses[103]!, batch12Witnesses[104]!, batch12Witnesses[105]!, batch12Witnesses[106]!,
      batch12Witnesses[107]!, batch12Witnesses[108]!, batch12Witnesses[109]!, batch12Witnesses[110]!,
      batch12Witnesses[111]!, batch12Witnesses[112]!, batch12Witnesses[113]!, batch12Witnesses[114]!,
      batch12Witnesses[115]!, batch12Witnesses[116]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨plain12_51, plain12_59, plain12_68, plain12_74, plain12_77, plain12_78,
      plain12_79, plain12_80, plain12_82, plain12_85, plain12_86, plain12_87,
      plain12_88, plain12_91, plain12_93, plain12_94, plain12_95, plain12_96,
      plain12_97, plain12_98, plain12_99, plain12_100, plain12_101, plain12_102,
      plain12_103, plain12_104, plain12_105, plain12_106, plain12_107, plain12_108,
      plain12_109, plain12_110, plain12_111, plain12_112, plain12_113, plain12_114,
      plain12_115, plain12_116⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast

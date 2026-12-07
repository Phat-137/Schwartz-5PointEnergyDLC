import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain04_50 from batch04Witnesses 50 axes [100] claims 4 cuts [26, 52, 78, 104, 130, 156, 180]
plain_case plain04_59 from batch04Witnesses 59 axes [252] claims 6 cuts [26, 52, 78, 104, 130, 156]
plain_case plain04_72 from batch04Witnesses 72 axes [89] claims 2 cuts [26, 52, 78, 104, 130, 156, 182, 192]
plain_case plain04_78 from batch04Witnesses 78 axes [80] claims 1 cuts [26, 52, 78, 104, 130, 156, 174]
plain_case plain04_85 from batch04Witnesses 85 axes [100] claims 5 cuts [26, 52, 78, 98]
plain_case plain04_86 from batch04Witnesses 86 axes [107] claims 3 cuts [26, 52, 78, 95]
plain_case plain04_87 from batch04Witnesses 87 axes [107] claims 1 cuts [26, 52, 78, 94]
plain_case plain04_88 from batch04Witnesses 88 axes [80] claims 1 cuts [26, 52, 78, 104, 130, 134]
plain_case plain04_90 from batch04Witnesses 90 axes [90] claims 1 cuts [26, 52, 78, 100]
plain_case plain04_91 from batch04Witnesses 91 axes [80] claims 1 cuts [26, 52, 78, 104, 121]
plain_case plain04_93 from batch04Witnesses 93 axes [80] claims 2 cuts [26, 52, 78, 104, 113]
plain_case plain04_96 from batch04Witnesses 96 axes [100] claims 1 cuts [26, 52, 78, 95]
plain_case plain04_97 from batch04Witnesses 97 axes [520] claims 27 cuts []
plain_case plain04_98 from batch04Witnesses 98 axes [126] claims 2 cuts [26, 52, 67]
plain_case plain04_99 from batch04Witnesses 99 axes [70] claims 1 cuts [26, 52, 78, 97]
plain_case plain04_100 from batch04Witnesses 100 axes [100] claims 1 cuts [26, 52, 60]
plain_case plain04_101 from batch04Witnesses 101 axes [115] claims 1 cuts [26, 52, 54]
plain_case plain04_102 from batch04Witnesses 102 axes [120] claims 1 cuts [26, 34]
plain_case plain04_103 from batch04Witnesses 103 axes [80] claims 2 cuts [26, 48]
plain_case plain04_105 from batch04Witnesses 105 axes [110] claims 2 cuts [26, 33]
plain_case plain04_106 from batch04Witnesses 106 axes [81] claims 2 cuts [26, 39]
plain_case plain04_107 from batch04Witnesses 107 axes [145] claims 1 cuts []
plain_case plain04_108 from batch04Witnesses 108 axes [82] claims 1 cuts [26, 30]
plain_case plain04_109 from batch04Witnesses 109 axes [113] claims 1 cuts []
plain_case plain04_110 from batch04Witnesses 110 axes [140] claims 3 cuts []
plain_case plain04_111 from batch04Witnesses 111 axes [145] claims 1 cuts []
plain_case plain04_112 from batch04Witnesses 112 axes [120] claims 1 cuts []
plain_case plain04_113 from batch04Witnesses 113 axes [150] claims 1 cuts []
plain_case plain04_115 from batch04Witnesses 115 axes [130] claims 1 cuts []
plain_case plain04_116 from batch04Witnesses 116 axes [192] claims 1 cuts []
plain_case plain04_117 from batch04Witnesses 117 axes [110] claims 1 cuts []

/-- Positive residuals for every three-factor witness without geometry in batch 04. -/
theorem part04 : Part batch04Witnesses 31 79 := by
  have selection : selected batch04Witnesses = [
      batch04Witnesses[50]!, batch04Witnesses[59]!, batch04Witnesses[72]!, batch04Witnesses[78]!,
      batch04Witnesses[85]!, batch04Witnesses[86]!, batch04Witnesses[87]!, batch04Witnesses[88]!,
      batch04Witnesses[90]!, batch04Witnesses[91]!, batch04Witnesses[93]!, batch04Witnesses[96]!,
      batch04Witnesses[97]!, batch04Witnesses[98]!, batch04Witnesses[99]!, batch04Witnesses[100]!,
      batch04Witnesses[101]!, batch04Witnesses[102]!, batch04Witnesses[103]!, batch04Witnesses[105]!,
      batch04Witnesses[106]!, batch04Witnesses[107]!, batch04Witnesses[108]!, batch04Witnesses[109]!,
      batch04Witnesses[110]!, batch04Witnesses[111]!, batch04Witnesses[112]!, batch04Witnesses[113]!,
      batch04Witnesses[115]!, batch04Witnesses[116]!, batch04Witnesses[117]!] := by rfl
  unfold Part
  rw [selection]
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨
      plain04_50, plain04_59, plain04_72, plain04_78, plain04_85, plain04_86, plain04_87,
      plain04_88, plain04_90, plain04_91, plain04_93, plain04_96, plain04_97, plain04_98,
      plain04_99, plain04_100, plain04_101, plain04_102, plain04_103, plain04_105,
      plain04_106, plain04_107, plain04_108, plain04_109, plain04_110, plain04_111,
      plain04_112, plain04_113, plain04_115, plain04_116, plain04_117⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast

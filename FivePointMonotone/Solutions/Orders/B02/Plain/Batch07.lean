import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain07_59 from batch07Witnesses 59 axes [122] claims 2 cuts [26, 52, 78, 104, 130, 156, 182, 190]
plain_case plain07_63 from batch07Witnesses 63 axes [252] claims 8 cuts [26, 52, 78, 104, 130, 147]
plain_case plain07_75 from batch07Witnesses 75 axes [95] claims 2 cuts [26, 52, 78, 104, 130, 146]
plain_case plain07_81 from batch07Witnesses 81 axes [80] claims 1 cuts [26, 52, 78, 104, 130, 156, 164]
plain_case plain07_84 from batch07Witnesses 84 axes [109] claims 1 cuts [26, 52, 78, 101]
plain_case plain07_85 from batch07Witnesses 85 axes [91] claims 3 cuts [26, 52, 78, 104, 119]
plain_case plain07_86 from batch07Witnesses 86 axes [84] claims 1 cuts [26, 52, 78, 104, 130, 141]
plain_case plain07_87 from batch07Witnesses 87 axes [90] claims 1 cuts [26, 52, 78, 104, 114]
plain_case plain07_88 from batch07Witnesses 88 axes [90] claims 4 cuts [26, 52, 78, 104, 109]
plain_case plain07_89 from batch07Witnesses 89 axes [112] claims 1 cuts [26, 52, 78, 104, 107]
plain_case plain07_90 from batch07Witnesses 90 axes [90] claims 3 cuts [26, 52, 78, 100]
plain_case plain07_92 from batch07Witnesses 92 axes [99] claims 1 cuts [26, 52, 78, 94]
plain_case plain07_93 from batch07Witnesses 93 axes [80] claims 1 cuts [26, 52, 78, 104, 115]
plain_case plain07_96 from batch07Witnesses 96 axes [20] claims 1 cuts [26, 52, 78, 93]
plain_case plain07_97 from batch07Witnesses 97 axes [87] claims 2 cuts [26, 52, 78, 89]
plain_case plain07_98 from batch07Witnesses 98 axes [102] claims 2 cuts [26, 52, 78, 81]
plain_case plain07_99 from batch07Witnesses 99 axes [90] claims 1 cuts [26, 52, 55]
plain_case plain07_101 from batch07Witnesses 101 axes [80] claims 1 cuts [26, 52, 57]
plain_case plain07_103 from batch07Witnesses 103 axes [90] claims 2 cuts [26, 39]
plain_case plain07_104 from batch07Witnesses 104 axes [95] claims 2 cuts [26, 38]
plain_case plain07_105 from batch07Witnesses 105 axes [92] claims 1 cuts [26, 33]
plain_case plain07_106 from batch07Witnesses 106 axes [165] claims 1 cuts []
plain_case plain07_107 from batch07Witnesses 107 axes [100] claims 1 cuts [26, 35]
plain_case plain07_108 from batch07Witnesses 108 axes [88] claims 1 cuts [26, 38]
plain_case plain07_109 from batch07Witnesses 109 axes [105] claims 1 cuts []
plain_case plain07_110 from batch07Witnesses 110 axes [180] claims 4 cuts []
plain_case plain07_111 from batch07Witnesses 111 axes [140] claims 1 cuts []
plain_case plain07_112 from batch07Witnesses 112 axes [150] claims 1 cuts []
plain_case plain07_113 from batch07Witnesses 113 axes [212] claims 1 cuts []
plain_case plain07_114 from batch07Witnesses 114 axes [82] claims 1 cuts []
plain_case plain07_115 from batch07Witnesses 115 axes [192] claims 1 cuts []
plain_case plain07_116 from batch07Witnesses 116 axes [130] claims 2 cuts []
plain_case plain07_117 from batch07Witnesses 117 axes [172] claims 1 cuts []

/-- Positive residuals for every three-factor witness without geometry in batch 07. -/
theorem part07 : Part batch07Witnesses 33 57 := by
  have selection : selected batch07Witnesses = [
      batch07Witnesses[59]!, batch07Witnesses[63]!, batch07Witnesses[75]!, batch07Witnesses[81]!,
      batch07Witnesses[84]!, batch07Witnesses[85]!, batch07Witnesses[86]!, batch07Witnesses[87]!,
      batch07Witnesses[88]!, batch07Witnesses[89]!, batch07Witnesses[90]!, batch07Witnesses[92]!,
      batch07Witnesses[93]!, batch07Witnesses[96]!, batch07Witnesses[97]!, batch07Witnesses[98]!,
      batch07Witnesses[99]!, batch07Witnesses[101]!, batch07Witnesses[103]!, batch07Witnesses[104]!,
      batch07Witnesses[105]!, batch07Witnesses[106]!, batch07Witnesses[107]!, batch07Witnesses[108]!,
      batch07Witnesses[109]!, batch07Witnesses[110]!, batch07Witnesses[111]!, batch07Witnesses[112]!,
      batch07Witnesses[113]!, batch07Witnesses[114]!, batch07Witnesses[115]!, batch07Witnesses[116]!,
      batch07Witnesses[117]!] := by rfl
  unfold Part
  rw [selection]
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨
      plain07_59, plain07_63, plain07_75, plain07_81, plain07_84, plain07_85, plain07_86,
      plain07_87, plain07_88, plain07_89, plain07_90, plain07_92, plain07_93, plain07_96,
      plain07_97, plain07_98, plain07_99, plain07_101, plain07_103, plain07_104, plain07_105,
      plain07_106, plain07_107, plain07_108, plain07_109, plain07_110, plain07_111,
      plain07_112, plain07_113, plain07_114, plain07_115, plain07_116, plain07_117⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast

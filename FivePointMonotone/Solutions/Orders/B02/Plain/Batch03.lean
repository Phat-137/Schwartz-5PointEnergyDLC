import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain03_9 from batch03Witnesses 9 axes [400] claims 54 cuts [26, 52, 78, 104, 130, 156, 182, 208, 220]
plain_case plain03_11 from batch03Witnesses 11 axes [661, 342] claims 629 cuts [26, 52, 78, 104, 130, 143]
plain_case plain03_28 from batch03Witnesses 28 axes [660, 555] claims 676 cuts [26, 52, 78, 97]
plain_case plain03_46 from batch03Witnesses 46 axes [99] claims 2 cuts [26, 52, 78, 104, 130, 156, 182, 208, 231]
plain_case plain03_54 from batch03Witnesses 54 axes [100] claims 2 cuts [26, 52, 78, 104, 130, 156, 167]
plain_case plain03_65 from batch03Witnesses 65 axes [660] claims 424 cuts [26, 52]
plain_case plain03_67 from batch03Witnesses 67 axes [100] claims 1 cuts [26, 52, 78, 104, 130, 138]
plain_case plain03_71 from batch03Witnesses 71 axes [380] claims 118 cuts [26, 39]
plain_case plain03_74 from batch03Witnesses 74 axes [100] claims 4 cuts [26, 52, 78, 104, 124]
plain_case plain03_77 from batch03Witnesses 77 axes [232] claims 6 cuts [26, 52, 78, 104, 118]
plain_case plain03_79 from batch03Witnesses 79 axes [109] claims 2 cuts [26, 52, 78, 104, 115]
plain_case plain03_83 from batch03Witnesses 83 axes [100] claims 1 cuts [26, 52, 78, 104, 130, 156, 157]
plain_case plain03_84 from batch03Witnesses 84 axes [104] claims 1 cuts [26, 52, 78, 103]
plain_case plain03_90 from batch03Witnesses 90 axes [80] claims 1 cuts [26, 52, 78, 104, 126]
plain_case plain03_92 from batch03Witnesses 92 axes [145] claims 1 cuts [26, 52, 78, 79]
plain_case plain03_93 from batch03Witnesses 93 axes [100] claims 1 cuts [26, 52, 78, 104, 113]
plain_case plain03_94 from batch03Witnesses 94 axes [99] claims 1 cuts [26, 52, 78, 88]
plain_case plain03_95 from batch03Witnesses 95 axes [98] claims 1 cuts [26, 52, 78, 101]
plain_case plain03_96 from batch03Witnesses 96 axes [90] claims 1 cuts [26, 52, 77]
plain_case plain03_98 from batch03Witnesses 98 axes [180] claims 3 cuts [26, 52, 67]
plain_case plain03_99 from batch03Witnesses 99 axes [160] claims 1 cuts [26, 52, 75]
plain_case plain03_100 from batch03Witnesses 100 axes [90] claims 2 cuts [26, 49]
plain_case plain03_101 from batch03Witnesses 101 axes [120] claims 2 cuts [26, 52, 56]
plain_case plain03_102 from batch03Witnesses 102 axes [120] claims 1 cuts [26, 34]
plain_case plain03_103 from batch03Witnesses 103 axes [80] claims 1 cuts [26, 47]
plain_case plain03_104 from batch03Witnesses 104 axes [90] claims 2 cuts [26, 37]
plain_case plain03_105 from batch03Witnesses 105 axes [100] claims 1 cuts [26, 41]
plain_case plain03_106 from batch03Witnesses 106 axes [154] claims 2 cuts []
plain_case plain03_107 from batch03Witnesses 107 axes [105] claims 1 cuts [26, 44]
plain_case plain03_108 from batch03Witnesses 108 axes [70] claims 1 cuts [26, 37]
plain_case plain03_110 from batch03Witnesses 110 axes [92] claims 2 cuts []
plain_case plain03_111 from batch03Witnesses 111 axes [120] claims 1 cuts []
plain_case plain03_112 from batch03Witnesses 112 axes [110] claims 1 cuts []
plain_case plain03_113 from batch03Witnesses 113 axes [140] claims 3 cuts []
plain_case plain03_114 from batch03Witnesses 114 axes [130] claims 1 cuts []
plain_case plain03_115 from batch03Witnesses 115 axes [212] claims 1 cuts []
plain_case plain03_116 from batch03Witnesses 116 axes [192] claims 1 cuts []
plain_case plain03_117 from batch03Witnesses 117 axes [120] claims 1 cuts []

/-- Positive residuals for every three-factor witness without geometry in batch 03. -/
theorem part03 : Part batch03Witnesses 38 1954 := by
  have selection : selected batch03Witnesses = [
      batch03Witnesses[9]!, batch03Witnesses[11]!, batch03Witnesses[28]!, batch03Witnesses[46]!,
      batch03Witnesses[54]!, batch03Witnesses[65]!, batch03Witnesses[67]!, batch03Witnesses[71]!,
      batch03Witnesses[74]!, batch03Witnesses[77]!, batch03Witnesses[79]!, batch03Witnesses[83]!,
      batch03Witnesses[84]!, batch03Witnesses[90]!, batch03Witnesses[92]!, batch03Witnesses[93]!,
      batch03Witnesses[94]!, batch03Witnesses[95]!, batch03Witnesses[96]!, batch03Witnesses[98]!,
      batch03Witnesses[99]!, batch03Witnesses[100]!, batch03Witnesses[101]!, batch03Witnesses[102]!,
      batch03Witnesses[103]!, batch03Witnesses[104]!, batch03Witnesses[105]!, batch03Witnesses[106]!,
      batch03Witnesses[107]!, batch03Witnesses[108]!, batch03Witnesses[110]!, batch03Witnesses[111]!,
      batch03Witnesses[112]!, batch03Witnesses[113]!, batch03Witnesses[114]!, batch03Witnesses[115]!,
      batch03Witnesses[116]!, batch03Witnesses[117]!] := by rfl
  unfold Part
  rw [selection]
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨
      plain03_9, plain03_11, plain03_28, plain03_46, plain03_54, plain03_65, plain03_67,
      plain03_71, plain03_74, plain03_77, plain03_79, plain03_83, plain03_84, plain03_90,
      plain03_92, plain03_93, plain03_94, plain03_95, plain03_96, plain03_98, plain03_99,
      plain03_100, plain03_101, plain03_102, plain03_103, plain03_104, plain03_105,
      plain03_106, plain03_107, plain03_108, plain03_110, plain03_111, plain03_112,
      plain03_113, plain03_114, plain03_115, plain03_116, plain03_117⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast

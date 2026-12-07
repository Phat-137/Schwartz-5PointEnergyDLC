import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain06_6 from batch06Witnesses 6 axes [630, 366, 453, 473] claims 42 cuts [26, 52, 78, 104, 130, 156, 175]
plain_case plain06_40 from batch06Witnesses 40 axes [430] claims 88 cuts [26, 52, 78, 103]
plain_case plain06_54 from batch06Witnesses 54 axes [211] claims 2 cuts [26, 52, 78, 104, 130, 156, 182, 203]
plain_case plain06_78 from batch06Witnesses 78 axes [112] claims 2 cuts [26, 52, 78, 104, 130, 140]
plain_case plain06_79 from batch06Witnesses 79 axes [112] claims 5 cuts [26, 52, 78, 104, 130, 138]
plain_case plain06_80 from batch06Witnesses 80 axes [80] claims 1 cuts [26, 52, 78, 104, 130, 156, 168]
plain_case plain06_84 from batch06Witnesses 84 axes [100] claims 4 cuts [26, 52, 78, 100]
plain_case plain06_85 from batch06Witnesses 85 axes [107] claims 1 cuts [26, 52, 78, 104, 120]
plain_case plain06_87 from batch06Witnesses 87 axes [80] claims 2 cuts [26, 52, 78, 104, 130, 140]
plain_case plain06_88 from batch06Witnesses 88 axes [90] claims 3 cuts [26, 52, 78, 104, 109]
plain_case plain06_89 from batch06Witnesses 89 axes [70] claims 1 cuts [26, 52, 78, 104, 130, 156, 167]
plain_case plain06_91 from batch06Witnesses 91 axes [90] claims 3 cuts [26, 52, 78, 99]
plain_case plain06_92 from batch06Witnesses 92 axes [100] claims 1 cuts [26, 52, 78]
plain_case plain06_94 from batch06Witnesses 94 axes [21] claims 1 cuts [26, 52, 78, 86]
plain_case plain06_96 from batch06Witnesses 96 axes [80] claims 1 cuts [26, 52, 78, 97]
plain_case plain06_97 from batch06Witnesses 97 axes [200] claims 4 cuts [26, 52, 57]
plain_case plain06_98 from batch06Witnesses 98 axes [100] claims 3 cuts [26, 52, 55]
plain_case plain06_99 from batch06Witnesses 99 axes [100] claims 1 cuts [26, 50]
plain_case plain06_100 from batch06Witnesses 100 axes [160] claims 2 cuts [26, 52, 61]
plain_case plain06_101 from batch06Witnesses 101 axes [80] claims 1 cuts [26, 52, 56]
plain_case plain06_102 from batch06Witnesses 102 axes [80] claims 1 cuts [26, 50]
plain_case plain06_103 from batch06Witnesses 103 axes [200] claims 4 cuts [26, 32]
plain_case plain06_104 from batch06Witnesses 104 axes [91] claims 1 cuts [26, 37]
plain_case plain06_105 from batch06Witnesses 105 axes [90] claims 2 cuts [26, 33]
plain_case plain06_107 from batch06Witnesses 107 axes [125] claims 1 cuts []
plain_case plain06_108 from batch06Witnesses 108 axes [145] claims 2 cuts []
plain_case plain06_109 from batch06Witnesses 109 axes [135] claims 2 cuts []
plain_case plain06_110 from batch06Witnesses 110 axes [130] claims 1 cuts []
plain_case plain06_111 from batch06Witnesses 111 axes [92] claims 1 cuts []
plain_case plain06_112 from batch06Witnesses 112 axes [140] claims 2 cuts []
plain_case plain06_113 from batch06Witnesses 113 axes [120] claims 1 cuts []
plain_case plain06_114 from batch06Witnesses 114 axes [110] claims 1 cuts []
plain_case plain06_115 from batch06Witnesses 115 axes [130] claims 1 cuts []

/-- Positive residuals for every three-factor witness without geometry in batch 06. -/
theorem part06 : Part batch06Witnesses 33 188 := by
  have selection : selected batch06Witnesses = [
      batch06Witnesses[6]!, batch06Witnesses[40]!, batch06Witnesses[54]!, batch06Witnesses[78]!,
      batch06Witnesses[79]!, batch06Witnesses[80]!, batch06Witnesses[84]!, batch06Witnesses[85]!,
      batch06Witnesses[87]!, batch06Witnesses[88]!, batch06Witnesses[89]!, batch06Witnesses[91]!,
      batch06Witnesses[92]!, batch06Witnesses[94]!, batch06Witnesses[96]!, batch06Witnesses[97]!,
      batch06Witnesses[98]!, batch06Witnesses[99]!, batch06Witnesses[100]!, batch06Witnesses[101]!,
      batch06Witnesses[102]!, batch06Witnesses[103]!, batch06Witnesses[104]!, batch06Witnesses[105]!,
      batch06Witnesses[107]!, batch06Witnesses[108]!, batch06Witnesses[109]!, batch06Witnesses[110]!,
      batch06Witnesses[111]!, batch06Witnesses[112]!, batch06Witnesses[113]!, batch06Witnesses[114]!,
      batch06Witnesses[115]!] := by rfl
  unfold Part
  rw [selection]
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨
      plain06_6, plain06_40, plain06_54, plain06_78, plain06_79, plain06_80, plain06_84,
      plain06_85, plain06_87, plain06_88, plain06_89, plain06_91, plain06_92, plain06_94,
      plain06_96, plain06_97, plain06_98, plain06_99, plain06_100, plain06_101, plain06_102,
      plain06_103, plain06_104, plain06_105, plain06_107, plain06_108, plain06_109,
      plain06_110, plain06_111, plain06_112, plain06_113, plain06_114, plain06_115⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast

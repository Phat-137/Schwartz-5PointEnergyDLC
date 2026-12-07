import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Fast
open FivePointMonotone.OrderCertificate

set_option maxRecDepth 32000
set_option maxHeartbeats 64000000
set_option Elab.async false

plain_case plain05_54 from batch05Witnesses 54 axes [200] claims 3 cuts [26, 52, 78, 104, 130, 156, 169]
plain_case plain05_67 from batch05Witnesses 67 axes [80] claims 1 cuts [26, 52, 78, 104, 130, 156, 182, 208]
plain_case plain05_74 from batch05Witnesses 74 axes [90] claims 3 cuts [26, 52, 78, 104, 130, 151]
plain_case plain05_75 from batch05Witnesses 75 axes [118] claims 1 cuts [26, 52, 78, 104, 123]
plain_case plain05_76 from batch05Witnesses 76 axes [101] claims 3 cuts [26, 52, 78, 104, 119]
plain_case plain05_81 from batch05Witnesses 81 axes [90] claims 1 cuts [26, 52, 78, 104, 130, 134]
plain_case plain05_85 from batch05Witnesses 85 axes [70] claims 1 cuts [26, 52, 78, 104, 130, 156, 182, 185]
plain_case plain05_90 from batch05Witnesses 90 axes [91] claims 1 cuts [26, 52, 78, 102]
plain_case plain05_91 from batch05Witnesses 91 axes [90] claims 1 cuts [26, 52, 78, 97]
plain_case plain05_93 from batch05Witnesses 93 axes [94] claims 1 cuts [26, 52, 78, 91]
plain_case plain05_94 from batch05Witnesses 94 axes [111] claims 1 cuts [26, 52, 78, 90]
plain_case plain05_95 from batch05Witnesses 95 axes [102] claims 1 cuts [26, 52, 78, 101]
plain_case plain05_96 from batch05Witnesses 96 axes [20] claims 1 cuts [26, 52, 78, 92]
plain_case plain05_97 from batch05Witnesses 97 axes [105] claims 1 cuts [26, 52, 78, 92]
plain_case plain05_98 from batch05Witnesses 98 axes [90] claims 2 cuts [26, 52, 64]
plain_case plain05_99 from batch05Witnesses 99 axes [100] claims 1 cuts [26, 43]
plain_case plain05_100 from batch05Witnesses 100 axes [90] claims 3 cuts [26, 51]
plain_case plain05_101 from batch05Witnesses 101 axes [120] claims 1 cuts [26, 40]
plain_case plain05_102 from batch05Witnesses 102 axes [124] claims 1 cuts [26, 52, 67]
plain_case plain05_103 from batch05Witnesses 103 axes [90] claims 1 cuts [26, 39]
plain_case plain05_105 from batch05Witnesses 105 axes [110] claims 1 cuts [26, 33]
plain_case plain05_106 from batch05Witnesses 106 axes [100] claims 1 cuts [26, 37]
plain_case plain05_107 from batch05Witnesses 107 axes [80] claims 1 cuts [26, 37]
plain_case plain05_108 from batch05Witnesses 108 axes [71] claims 1 cuts [26, 33]
plain_case plain05_109 from batch05Witnesses 109 axes [135] claims 1 cuts []
plain_case plain05_110 from batch05Witnesses 110 axes [232] claims 1 cuts []
plain_case plain05_111 from batch05Witnesses 111 axes [140] claims 1 cuts []
plain_case plain05_112 from batch05Witnesses 112 axes [212] claims 1 cuts []
plain_case plain05_113 from batch05Witnesses 113 axes [140] claims 1 cuts []
plain_case plain05_115 from batch05Witnesses 115 axes [120] claims 1 cuts []
plain_case plain05_116 from batch05Witnesses 116 axes [110] claims 1 cuts []

/-- Positive residuals for every three-factor witness without geometry in batch 05. -/
theorem part05 : Part batch05Witnesses 31 40 := by
  have selection : selected batch05Witnesses = [
      batch05Witnesses[54]!, batch05Witnesses[67]!, batch05Witnesses[74]!, batch05Witnesses[75]!,
      batch05Witnesses[76]!, batch05Witnesses[81]!, batch05Witnesses[85]!, batch05Witnesses[90]!,
      batch05Witnesses[91]!, batch05Witnesses[93]!, batch05Witnesses[94]!, batch05Witnesses[95]!,
      batch05Witnesses[96]!, batch05Witnesses[97]!, batch05Witnesses[98]!, batch05Witnesses[99]!,
      batch05Witnesses[100]!, batch05Witnesses[101]!, batch05Witnesses[102]!, batch05Witnesses[103]!,
      batch05Witnesses[105]!, batch05Witnesses[106]!, batch05Witnesses[107]!, batch05Witnesses[108]!,
      batch05Witnesses[109]!, batch05Witnesses[110]!, batch05Witnesses[111]!, batch05Witnesses[112]!,
      batch05Witnesses[113]!, batch05Witnesses[115]!, batch05Witnesses[116]!] := by rfl
  unfold Part
  rw [selection]
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨
      plain05_54, plain05_67, plain05_74, plain05_75, plain05_76, plain05_81, plain05_85,
      plain05_90, plain05_91, plain05_93, plain05_94, plain05_95, plain05_96, plain05_97,
      plain05_98, plain05_99, plain05_100, plain05_101, plain05_102, plain05_103, plain05_105,
      plain05_106, plain05_107, plain05_108, plain05_109, plain05_110, plain05_111,
      plain05_112, plain05_113, plain05_115, plain05_116⟩

end FivePointMonotone.Solutions.Orders.Batches.Fast

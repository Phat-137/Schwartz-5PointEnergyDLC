import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case fixed12_13 from batch12Witnesses 13 bits 110 axes [90] claims 1 cuts [144, 242, 455]
geometric_case fixed12_21 from batch12Witnesses 21 bits 79 axes [117] claims 1 cuts [116, 197, 324]
geometric_case fixed12_24 from batch12Witnesses 24 bits 108 axes [90] claims 1 cuts [142, 225, 361]
geometric_case fixed12_25 from batch12Witnesses 25 bits 77 axes [100] claims 1 cuts [125, 212, 347]
geometric_case fixed12_27 from batch12Witnesses 27 bits 103 axes [89] claims 1 cuts [107, 233, 272]
geometric_case fixed12_29 from batch12Witnesses 29 bits 114 axes [90] claims 1 cuts [151, 232, 392]
geometric_case fixed12_30 from batch12Witnesses 30 bits 97 axes [100] claims 1 cuts [111, 261]
geometric_case fixed12_31 from batch12Witnesses 31 bits 95 axes [90] claims 1 cuts [140, 224, 377]
geometric_case fixed12_32 from batch12Witnesses 32 bits 93 axes [80] claims 1 cuts [149, 376]
geometric_case fixed12_33 from batch12Witnesses 33 bits 95 axes [80] claims 1 cuts [145, 229, 366]
geometric_case fixed12_34 from batch12Witnesses 34 bits 62 axes [100] claims 1 cuts [128, 290]
geometric_case fixed12_36 from batch12Witnesses 36 bits 92 axes [80] claims 1 cuts [102, 230]
geometric_case fixed12_37 from batch12Witnesses 37 bits 95 axes [91] claims 1 cuts [124, 276]
geometric_case fixed12_38 from batch12Witnesses 38 bits 53 axes [107] claims 1 cuts [125, 271]
geometric_case fixed12_39 from batch12Witnesses 39 bits 74 axes [67] claims 1 cuts [99, 221]
geometric_case fixed12_40 from batch12Witnesses 40 bits 95 axes [90] claims 1 cuts [117, 260]
geometric_case fixed12_41 from batch12Witnesses 41 bits 89 axes [99] claims 1 cuts [143, 319]
geometric_case fixed12_42 from batch12Witnesses 42 bits 89 axes [88] claims 1 cuts [105, 249]
geometric_case fixed12_43 from batch12Witnesses 43 bits 101 axes [54] claims 1 cuts [110, 246]
geometric_case fixed12_44 from batch12Witnesses 44 bits 71 axes [90] claims 1 cuts [111, 243]
geometric_case fixed12_45 from batch12Witnesses 45 bits 84 axes [100] claims 1 cuts [108, 238]
geometric_case fixed12_46 from batch12Witnesses 46 bits 97 axes [90] claims 1 cuts [108, 235]
geometric_case fixed12_47 from batch12Witnesses 47 bits 94 axes [79] claims 1 cuts [104, 228]
geometric_case fixed12_49 from batch12Witnesses 49 bits 67 axes [27] claims 1 cuts [91, 181]
geometric_case fixed12_50 from batch12Witnesses 50 bits 49 axes [54] claims 1 cuts [80, 180]
geometric_case fixed12_52 from batch12Witnesses 52 bits 91 axes [90] claims 1 cuts [106, 211]
geometric_case fixed12_53 from batch12Witnesses 53 bits 95 axes [58] claims 1 cuts [95, 207]
geometric_case fixed12_54 from batch12Witnesses 54 bits 85 axes [27] claims 1 cuts [97, 205]
geometric_case fixed12_55 from batch12Witnesses 55 bits 78 axes [80] claims 1 cuts [120, 248]
geometric_case fixed12_58 from batch12Witnesses 58 bits 77 axes [80] claims 1 cuts [120, 237]
geometric_case fixed12_60 from batch12Witnesses 60 bits 70 axes [89] claims 1 cuts [148, 289]
geometric_case fixed12_61 from batch12Witnesses 61 bits 83 axes [80] claims 1 cuts [124, 225]
geometric_case fixed12_62 from batch12Witnesses 62 bits 54 axes [70] claims 1 cuts []
geometric_case fixed12_63 from batch12Witnesses 63 bits 97 axes [58] claims 1 cuts [108, 219]
geometric_case fixed12_64 from batch12Witnesses 64 bits 81 axes [90] claims 1 cuts [147, 277]
geometric_case fixed12_65 from batch12Witnesses 65 bits 69 axes [9] claims 1 cuts []
geometric_case fixed12_66 from batch12Witnesses 66 bits 89 axes [60] claims 1 cuts []
geometric_case fixed12_67 from batch12Witnesses 67 bits 72 axes [64] claims 1 cuts []
geometric_case fixed12_69 from batch12Witnesses 69 bits 88 axes [71] claims 1 cuts [104, 201]
geometric_case fixed12_70 from batch12Witnesses 70 bits 53 axes [34] claims 1 cuts []
geometric_case fixed12_71 from batch12Witnesses 71 bits 76 axes [45] claims 1 cuts []
geometric_case fixed12_72 from batch12Witnesses 72 bits 69 axes [17] claims 1 cuts [102, 192]
geometric_case fixed12_73 from batch12Witnesses 73 bits 57 axes [9] claims 1 cuts [85, 154]
geometric_case fixed12_75 from batch12Witnesses 75 bits 96 axes [70] claims 1 cuts [134, 232]
geometric_case fixed12_76 from batch12Witnesses 76 bits 77 axes [59] claims 1 cuts []
geometric_case fixed12_81 from batch12Witnesses 81 bits 58 axes [60] claims 1 cuts []
geometric_case fixed12_83 from batch12Witnesses 83 bits 70 axes [51] claims 1 cuts []
geometric_case fixed12_84 from batch12Witnesses 84 bits 102 axes [62] claims 1 cuts [106, 196]
geometric_case fixed12_89 from batch12Witnesses 89 bits 59 axes [7] claims 1 cuts []
geometric_case fixed12_90 from batch12Witnesses 90 bits 50 axes [70] claims 1 cuts []
geometric_case fixed12_92 from batch12Witnesses 92 bits 99 axes [60] claims 1 cuts []

theorem fixed12 : Part true batch12Witnesses 51 51 := by
  have list : selected true batch12Witnesses = [
      batch12Witnesses[13]!, batch12Witnesses[21]!, batch12Witnesses[24]!, batch12Witnesses[25]!,
      batch12Witnesses[27]!, batch12Witnesses[29]!, batch12Witnesses[30]!, batch12Witnesses[31]!,
      batch12Witnesses[32]!, batch12Witnesses[33]!, batch12Witnesses[34]!, batch12Witnesses[36]!,
      batch12Witnesses[37]!, batch12Witnesses[38]!, batch12Witnesses[39]!, batch12Witnesses[40]!,
      batch12Witnesses[41]!, batch12Witnesses[42]!, batch12Witnesses[43]!, batch12Witnesses[44]!,
      batch12Witnesses[45]!, batch12Witnesses[46]!, batch12Witnesses[47]!, batch12Witnesses[49]!,
      batch12Witnesses[50]!, batch12Witnesses[52]!, batch12Witnesses[53]!, batch12Witnesses[54]!,
      batch12Witnesses[55]!, batch12Witnesses[58]!, batch12Witnesses[60]!, batch12Witnesses[61]!,
      batch12Witnesses[62]!, batch12Witnesses[63]!, batch12Witnesses[64]!, batch12Witnesses[65]!,
      batch12Witnesses[66]!, batch12Witnesses[67]!, batch12Witnesses[69]!, batch12Witnesses[70]!,
      batch12Witnesses[71]!, batch12Witnesses[72]!, batch12Witnesses[73]!, batch12Witnesses[75]!,
      batch12Witnesses[76]!, batch12Witnesses[81]!, batch12Witnesses[83]!, batch12Witnesses[84]!,
      batch12Witnesses[89]!, batch12Witnesses[90]!, batch12Witnesses[92]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨fixed12_13, fixed12_21, fixed12_24, fixed12_25, fixed12_27, fixed12_29,
      fixed12_30, fixed12_31, fixed12_32, fixed12_33, fixed12_34, fixed12_36,
      fixed12_37, fixed12_38, fixed12_39, fixed12_40, fixed12_41, fixed12_42,
      fixed12_43, fixed12_44, fixed12_45, fixed12_46, fixed12_47, fixed12_49,
      fixed12_50, fixed12_52, fixed12_53, fixed12_54, fixed12_55, fixed12_58,
      fixed12_60, fixed12_61, fixed12_62, fixed12_63, fixed12_64, fixed12_65,
      fixed12_66, fixed12_67, fixed12_69, fixed12_70, fixed12_71, fixed12_72,
      fixed12_73, fixed12_75, fixed12_76, fixed12_81, fixed12_83, fixed12_84,
      fixed12_89, fixed12_90, fixed12_92⟩

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

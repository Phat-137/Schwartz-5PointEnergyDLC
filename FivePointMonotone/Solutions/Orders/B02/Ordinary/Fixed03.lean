import FivePointMonotone.Solutions.Orders.B02.Ordinary

namespace FivePointMonotone.Solutions.Orders.Batches.Ordinary
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case fixed03_12 from batch03Witnesses 12 bits 125 axes [100] claims 1 cuts [154, 254, 457]
geometric_case fixed03_13 from batch03Witnesses 13 bits 134 axes [100] claims 1 cuts [153, 247, 446]
geometric_case fixed03_17 from batch03Witnesses 17 bits 103 axes [100] claims 1 cuts [130, 307, 346]
geometric_case fixed03_18 from batch03Witnesses 18 bits 153 axes [98] claims 1 cuts [142, 239, 412]
geometric_case fixed03_19 from batch03Witnesses 19 bits 113 axes [100] claims 1 cuts [135, 225, 403]
geometric_case fixed03_22 from batch03Witnesses 22 bits 91 axes [119] claims 1 cuts [140, 234, 375]
geometric_case fixed03_24 from batch03Witnesses 24 bits 88 axes [100] claims 1 cuts [106, 173, 289]
geometric_case fixed03_26 from batch03Witnesses 26 bits 114 axes [90] claims 1 cuts [137, 284, 335]
geometric_case fixed03_30 from batch03Witnesses 30 bits 112 axes [90] claims 1 cuts [128, 312]
geometric_case fixed03_31 from batch03Witnesses 31 bits 78 axes [27] claims 1 cuts [102, 252]
geometric_case fixed03_32 from batch03Witnesses 32 bits 109 axes [91] claims 1 cuts [126, 299]
geometric_case fixed03_33 from batch03Witnesses 33 bits 104 axes [90] claims 1 cuts [126, 293]
geometric_case fixed03_34 from batch03Witnesses 34 bits 93 axes [90] claims 1 cuts [142, 240, 356]
geometric_case fixed03_35 from batch03Witnesses 35 bits 70 axes [37] claims 1 cuts [102, 233]
geometric_case fixed03_37 from batch03Witnesses 37 bits 96 axes [90] claims 1 cuts [127, 273]
geometric_case fixed03_38 from batch03Witnesses 38 bits 92 axes [100] claims 1 cuts [146, 333]
geometric_case fixed03_39 from batch03Witnesses 39 bits 117 axes [80] claims 1 cuts [147, 327]
geometric_case fixed03_40 from batch03Witnesses 40 bits 83 axes [69] claims 1 cuts [101, 214]
geometric_case fixed03_42 from batch03Witnesses 42 bits 80 axes [24] claims 1 cuts [112, 249]
geometric_case fixed03_43 from batch03Witnesses 43 bits 91 axes [64] claims 1 cuts [111, 244]
geometric_case fixed03_44 from batch03Witnesses 44 bits 91 axes [90] claims 1 cuts [121, 240]
geometric_case fixed03_45 from batch03Witnesses 45 bits 55 axes [56] claims 1 cuts [96, 196]
geometric_case fixed03_47 from batch03Witnesses 47 bits 68 axes [14] claims 1 cuts [101, 227]
geometric_case fixed03_48 from batch03Witnesses 48 bits 91 axes [90] claims 1 cuts [105, 222]
geometric_case fixed03_49 from batch03Witnesses 49 bits 68 axes [14] claims 1 cuts [105, 218]
geometric_case fixed03_50 from batch03Witnesses 50 bits 55 axes [18] claims 1 cuts [98, 178]
geometric_case fixed03_51 from batch03Witnesses 51 bits 84 axes [90] claims 1 cuts [99, 212]
geometric_case fixed03_53 from batch03Witnesses 53 bits 51 axes [17] claims 1 cuts [104, 206]
geometric_case fixed03_55 from batch03Witnesses 55 bits 95 axes [80] claims 1 cuts [144, 312]
geometric_case fixed03_56 from batch03Witnesses 56 bits 68 axes [60] claims 1 cuts [103, 196]
geometric_case fixed03_57 from batch03Witnesses 57 bits 95 axes [80] claims 1 cuts [130, 240]
geometric_case fixed03_58 from batch03Witnesses 58 bits 57 axes [40] claims 1 cuts []
geometric_case fixed03_59 from batch03Witnesses 59 bits 67 axes [100] claims 1 cuts [114, 231]
geometric_case fixed03_60 from batch03Witnesses 60 bits 59 axes [80] claims 1 cuts []
geometric_case fixed03_61 from batch03Witnesses 61 bits 93 axes [80] claims 1 cuts [138, 283]
geometric_case fixed03_63 from batch03Witnesses 63 bits 90 axes [80] claims 1 cuts [115, 219]
geometric_case fixed03_64 from batch03Witnesses 64 bits 72 axes [25] claims 1 cuts [94, 175]
geometric_case fixed03_66 from batch03Witnesses 66 bits 67 axes [70] claims 1 cuts []
geometric_case fixed03_68 from batch03Witnesses 68 bits 58 axes [81] claims 1 cuts []
geometric_case fixed03_69 from batch03Witnesses 69 bits 57 axes [130] claims 1 cuts []
geometric_case fixed03_70 from batch03Witnesses 70 bits 98 axes [60] claims 1 cuts [105, 197]
geometric_case fixed03_72 from batch03Witnesses 72 bits 73 axes [47] claims 1 cuts [103, 192]
geometric_case fixed03_73 from batch03Witnesses 73 bits 54 axes [40] claims 1 cuts []
geometric_case fixed03_75 from batch03Witnesses 75 bits 69 axes [24] claims 1 cuts []
geometric_case fixed03_76 from batch03Witnesses 76 bits 51 axes [18] claims 1 cuts [68, 120]
geometric_case fixed03_78 from batch03Witnesses 78 bits 65 axes [70] claims 1 cuts []
geometric_case fixed03_80 from batch03Witnesses 80 bits 44 axes [90] claims 1 cuts []
geometric_case fixed03_81 from batch03Witnesses 81 bits 69 axes [60] claims 1 cuts []
geometric_case fixed03_82 from batch03Witnesses 82 bits 51 axes [23] claims 1 cuts []
geometric_case fixed03_85 from batch03Witnesses 85 bits 47 axes [79] claims 1 cuts []
geometric_case fixed03_87 from batch03Witnesses 87 bits 53 axes [14] claims 1 cuts []
geometric_case fixed03_88 from batch03Witnesses 88 bits 75 axes [70] claims 1 cuts []
geometric_case fixed03_89 from batch03Witnesses 89 bits 42 axes [28] claims 1 cuts []
geometric_case fixed03_91 from batch03Witnesses 91 bits 64 axes [47] claims 1 cuts []
geometric_case fixed03_97 from batch03Witnesses 97 bits 50 axes [60] claims 1 cuts []

theorem fixed03 : Part true batch03Witnesses 55 55 := by
  have list : selected true batch03Witnesses = [
      batch03Witnesses[12]!, batch03Witnesses[13]!, batch03Witnesses[17]!, batch03Witnesses[18]!,
      batch03Witnesses[19]!, batch03Witnesses[22]!, batch03Witnesses[24]!, batch03Witnesses[26]!,
      batch03Witnesses[30]!, batch03Witnesses[31]!, batch03Witnesses[32]!, batch03Witnesses[33]!,
      batch03Witnesses[34]!, batch03Witnesses[35]!, batch03Witnesses[37]!, batch03Witnesses[38]!,
      batch03Witnesses[39]!, batch03Witnesses[40]!, batch03Witnesses[42]!, batch03Witnesses[43]!,
      batch03Witnesses[44]!, batch03Witnesses[45]!, batch03Witnesses[47]!, batch03Witnesses[48]!,
      batch03Witnesses[49]!, batch03Witnesses[50]!, batch03Witnesses[51]!, batch03Witnesses[53]!,
      batch03Witnesses[55]!, batch03Witnesses[56]!, batch03Witnesses[57]!, batch03Witnesses[58]!,
      batch03Witnesses[59]!, batch03Witnesses[60]!, batch03Witnesses[61]!, batch03Witnesses[63]!,
      batch03Witnesses[64]!, batch03Witnesses[66]!, batch03Witnesses[68]!, batch03Witnesses[69]!,
      batch03Witnesses[70]!, batch03Witnesses[72]!, batch03Witnesses[73]!, batch03Witnesses[75]!,
      batch03Witnesses[76]!, batch03Witnesses[78]!, batch03Witnesses[80]!, batch03Witnesses[81]!,
      batch03Witnesses[82]!, batch03Witnesses[85]!, batch03Witnesses[87]!, batch03Witnesses[88]!,
      batch03Witnesses[89]!, batch03Witnesses[91]!, batch03Witnesses[97]!] := by rfl
  unfold Part
  rw [list]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨fixed03_12, fixed03_13, fixed03_17, fixed03_18, fixed03_19, fixed03_22,
      fixed03_24, fixed03_26, fixed03_30, fixed03_31, fixed03_32, fixed03_33,
      fixed03_34, fixed03_35, fixed03_37, fixed03_38, fixed03_39, fixed03_40,
      fixed03_42, fixed03_43, fixed03_44, fixed03_45, fixed03_47, fixed03_48,
      fixed03_49, fixed03_50, fixed03_51, fixed03_53, fixed03_55, fixed03_56,
      fixed03_57, fixed03_58, fixed03_59, fixed03_60, fixed03_61, fixed03_63,
      fixed03_64, fixed03_66, fixed03_68, fixed03_69, fixed03_70, fixed03_72,
      fixed03_73, fixed03_75, fixed03_76, fixed03_78, fixed03_80, fixed03_81,
      fixed03_82, fixed03_85, fixed03_87, fixed03_88, fixed03_89, fixed03_91,
      fixed03_97⟩

end FivePointMonotone.Solutions.Orders.Batches.Ordinary

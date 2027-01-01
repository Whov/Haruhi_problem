import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee330 : and (gapC PR612 1150 1224 U612 674 57) (leftC 71 PR260 1150 1044 U260 1044 [] 2147483647) = true := by decide +kernel
theorem g612_674 : gapC PR612 1150 1224 U612 674 57 = true := (and_t.mp ee330).1
theorem l260_0 : leftC 71 PR260 1150 1044 U260 1044 [] 2147483647 = true := (and_t.mp ee330).2
theorem ee491 : and (gapC PR235 1150 1134 U235 0 362) (leftC 71 PR287 1150 1139 U287 1139 [] 2147483647) = true := by decide +kernel
theorem g235_0 : gapC PR235 1150 1134 U235 0 362 = true := (and_t.mp ee491).1
theorem l287_0 : leftC 71 PR287 1150 1139 U287 1139 [] 2147483647 = true := (and_t.mp ee491).2
theorem ee1068 : and (gapC PR215 1066 1065 U215 0 8) (gapC PR102 1150 1149 U102 550 290) = true := by decide +kernel
theorem g215_0 : gapC PR215 1066 1065 U215 0 8 = true := (and_t.mp ee1068).1
theorem g102_550 : gapC PR102 1150 1149 U102 550 290 = true := (and_t.mp ee1068).2
theorem ee782 : and (rightsC 71 360 PR362 982 944 U362 90 2531 1764 [([29, 29, 29], 4294967295), ([29], 3758096383)]) (rightsC 71 360 PR413 1150 1012 U413 182 2145 595 [([], 4294967295)]) = true := by decide +kernel
theorem r362_0 : rightsC 71 360 PR362 982 944 U362 90 2531 1764 [([29, 29, 29], 4294967295), ([29], 3758096383)] = true := (and_t.mp ee782).1
theorem r413_0 : rightsC 71 360 PR413 1150 1012 U413 182 2145 595 [([], 4294967295)] = true := (and_t.mp ee782).2
theorem g50_0 : gapC PR50 1150 1149 U50 0 420 = true := by decide +kernel
end N7

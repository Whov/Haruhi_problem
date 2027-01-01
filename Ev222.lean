import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee786 : and (gapC PR51 1150 1149 U51 396 444) (smallC 136 71 360 1 true p196 [([], 4294967295)] PR196 904 568 0 U196 93 2191 97649 1456) = true := by decide +kernel
theorem g51_396 : gapC PR51 1150 1149 U51 396 444 = true := (and_t.mp ee786).1
theorem s196 : smallC 136 71 360 1 true p196 [([], 4294967295)] PR196 904 568 0 U196 93 2191 97649 1456 = true := (and_t.mp ee786).2
theorem ee446 : and (rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([27, 29, 29], 3758096383), ([27, 29, 29, 29], 4227858431)]) (leftC 71 PR235 1150 1134 U235 1134 [] 2147483647) = true := by decide +kernel
theorem r135_11 : rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([27, 29, 29], 3758096383), ([27, 29, 29, 29], 4227858431)] = true := (and_t.mp ee446).1
theorem l235_0 : leftC 71 PR235 1150 1134 U235 1134 [] 2147483647 = true := (and_t.mp ee446).2
theorem ee1079 : and (gapC PR215 1066 1065 U215 475 19) (rightsC 71 360 PR328 1150 1103 U328 161 2137 894 [([], 4294967295)]) = true := by decide +kernel
theorem g215_475 : gapC PR215 1066 1065 U215 475 19 = true := (and_t.mp ee1079).1
theorem r328_0 : rightsC 71 360 PR328 1150 1103 U328 161 2137 894 [([], 4294967295)] = true := (and_t.mp ee1079).2
theorem ee599 : and (gapC PR385 1150 1148 U385 368 472) (gapC PR257 1150 1070 U257 674 166) = true := by decide +kernel
theorem g385_368 : gapC PR385 1150 1148 U385 368 472 = true := (and_t.mp ee599).1
theorem g257_674 : gapC PR257 1150 1070 U257 674 166 = true := (and_t.mp ee599).2
theorem g283_0 : gapC PR283 1150 1147 U283 0 194 = true := by decide +kernel
end N7

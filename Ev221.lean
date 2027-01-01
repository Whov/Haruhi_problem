import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee646 : and (gapC PR610 1150 1149 U610 95 49) (gapP PR215 1066 1065 U215 152 4 [29, 29, 29] 2013265919) = true := by decide +kernel
theorem g610_95 : gapC PR610 1150 1149 U610 95 49 = true := (and_t.mp ee646).1
theorem g215_152_4_3 : gapP PR215 1066 1065 U215 152 4 [29, 29, 29] 2013265919 = true := (and_t.mp ee646).2
theorem ee397 : and (gapC PR388 1150 1124 U388 0 482) (leftC 71 PR448 1150 1022 U448 1022 [] 2147483647) = true := by decide +kernel
theorem g388_0 : gapC PR388 1150 1124 U388 0 482 = true := (and_t.mp ee397).1
theorem l448_0 : leftC 71 PR448 1150 1022 U448 1022 [] 2147483647 = true := (and_t.mp ee397).2
theorem ee963 : and (gapP PR610 1150 1149 U610 486 4 [29] 1610612735) (smallC 136 71 360 1 true p502 [([], 4294967295)] PR502 1150 886 0 U502 119 1130 130577 4860) = true := by decide +kernel
theorem g610_486_4_1 : gapP PR610 1150 1149 U610 486 4 [29] 1610612735 = true := (and_t.mp ee963).1
theorem s502 : smallC 136 71 360 1 true p502 [([], 4294967295)] PR502 1150 886 0 U502 119 1130 130577 4860 = true := (and_t.mp ee963).2
theorem ee955 : and (rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([27, 10], 4294967295)]) (gapC PR248 1150 1074 U248 559 281) = true := by decide +kernel
theorem r135_6 : rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([27, 10], 4294967295)] = true := (and_t.mp ee955).1
theorem g248_559 : gapC PR248 1150 1074 U248 559 281 = true := (and_t.mp ee955).2
theorem g421_0 : gapC PR421 1150 1046 U421 0 326 = true := by decide +kernel
end N7

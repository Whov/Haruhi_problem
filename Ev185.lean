import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee363 : and (gapC PR215 1066 1065 U215 188 20) (leftC 71 PR601 1150 1102 U601 1102 [] 2147483647) = true := by decide +kernel
theorem g215_188 : gapC PR215 1066 1065 U215 188 20 = true := (and_t.mp ee363).1
theorem l601_0 : leftC 71 PR601 1150 1102 U601 1102 [] 2147483647 = true := (and_t.mp ee363).2
theorem ee604 : and (gapC PR612 1150 1224 U612 433 11) (leftC 71 PR490 1150 995 U490 995 [] 2147483647) = true := by decide +kernel
theorem g612_433 : gapC PR612 1150 1224 U612 433 11 = true := (and_t.mp ee604).1
theorem l490_0 : leftC 71 PR490 1150 995 U490 995 [] 2147483647 = true := (and_t.mp ee604).2
theorem ee769 : and (smallC 136 71 360 1 true p345 [([], 4160749567), ([27], 3758096383)] PR345 1150 954 0 U345 219 2570 130304 2901) (smallC 136 71 360 1 true p410 [([], 4294967295)] PR410 1042 661 0 U410 119 4901 115348 7228) = true := by decide +kernel
theorem s345 : smallC 136 71 360 1 true p345 [([], 4160749567), ([27], 3758096383)] PR345 1150 954 0 U345 219 2570 130304 2901 = true := (and_t.mp ee769).1
theorem s410 : smallC 136 71 360 1 true p410 [([], 4294967295)] PR410 1042 661 0 U410 119 4901 115348 7228 = true := (and_t.mp ee769).2
theorem ee1076 : and (rightsC 71 360 PR601 1150 1102 U601 111 2486 4314 [([], 4294967295)]) (rightsC 71 360 PR560 1150 1149 U560 324 1457 1200 [([27], 3758096383)]) = true := by decide +kernel
theorem r601_0 : rightsC 71 360 PR601 1150 1102 U601 111 2486 4314 [([], 4294967295)] = true := (and_t.mp ee1076).1
theorem r560_2 : rightsC 71 360 PR560 1150 1149 U560 324 1457 1200 [([27], 3758096383)] = true := (and_t.mp ee1076).2
theorem g242_0 : gapC PR242 1150 1134 U242 0 307 = true := by decide +kernel
end N7

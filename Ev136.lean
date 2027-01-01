import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee520 : and (gapC PR610 1150 1149 U610 661 54) (smallC 136 71 360 1 true p378 [([], 4294967295)] PR378 1150 792 0 U378 373 3997 86291 752) = true := by decide +kernel
theorem g610_661 : gapC PR610 1150 1149 U610 661 54 = true := (and_t.mp ee520).1
theorem s378 : smallC 136 71 360 1 true p378 [([], 4294967295)] PR378 1150 792 0 U378 373 3997 86291 752 = true := (and_t.mp ee520).2
theorem ee579 : and (gapC PR363 1150 1149 U363 134 34) (gapC PR329 1150 1058 U329 727 113) = true := by decide +kernel
theorem g363_134 : gapC PR363 1150 1149 U363 134 34 = true := (and_t.mp ee579).1
theorem g329_727 : gapC PR329 1150 1058 U329 727 113 = true := (and_t.mp ee579).2
theorem ee534 : and (rightsC 71 360 PR364 1150 1147 U364 182 1016 2652 [([], 3758096383)]) (leftC 71 PR239 1150 1123 U239 1123 [] 2147483647) = true := by decide +kernel
theorem r364_0 : rightsC 71 360 PR364 1150 1147 U364 182 1016 2652 [([], 3758096383)] = true := (and_t.mp ee534).1
theorem l239_0 : leftC 71 PR239 1150 1123 U239 1123 [] 2147483647 = true := (and_t.mp ee534).2
theorem ee1117 : and (rightsC 71 360 PR365 1150 1096 U365 111 912 1754 [([], 4294967295)]) (rightsC 71 360 PR21 1150 1068 U21 161 2717 421 [([], 4294967295)]) = true := by decide +kernel
theorem r365_0 : rightsC 71 360 PR365 1150 1096 U365 111 912 1754 [([], 4294967295)] = true := (and_t.mp ee1117).1
theorem r21_0 : rightsC 71 360 PR21 1150 1068 U21 161 2717 421 [([], 4294967295)] = true := (and_t.mp ee1117).2
theorem g82_0 : gapC PR82 1150 1148 U82 0 482 = true := by decide +kernel
theorem g581_0 : gapC PR581 1150 1102 U581 0 152 = true := by decide +kernel
end N7

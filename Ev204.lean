import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee447 : and (gapC PR225 1150 1142 U225 494 136) (leftC 71 PR329 1150 1058 U329 1058 [] 2147483647) = true := by decide +kernel
theorem g225_494 : gapC PR225 1150 1142 U225 494 136 = true := (and_t.mp ee447).1
theorem l329_0 : leftC 71 PR329 1150 1058 U329 1058 [] 2147483647 = true := (and_t.mp ee447).2
theorem ee852 : and (gapC PR610 1150 1149 U610 318 8) (rightsC 71 360 PR249 1150 1001 U249 190 2367 276 [([], 4294967295)]) = true := by decide +kernel
theorem g610_318 : gapC PR610 1150 1149 U610 318 8 = true := (and_t.mp ee852).1
theorem r249_0 : rightsC 71 360 PR249 1150 1001 U249 190 2367 276 [([], 4294967295)] = true := (and_t.mp ee852).2
theorem ee595 : and (smallC 136 71 360 1 true p251 [([], 4294967295)] PR251 1150 1032 0 U251 119 1158 133589 1994) (leftC 71 PR310 1150 1126 U310 1126 [] 2147483647) = true := by decide +kernel
theorem s251 : smallC 136 71 360 1 true p251 [([], 4294967295)] PR251 1150 1032 0 U251 119 1158 133589 1994 = true := (and_t.mp ee595).1
theorem l310_0 : leftC 71 PR310 1150 1126 U310 1126 [] 2147483647 = true := (and_t.mp ee595).2
theorem ee1012 : and (smallC 136 71 360 1 true p375 [([], 4294967295)] PR375 1150 1012 0 U375 111 2940 135484 3529) (rightsC 71 360 PR250 1150 1094 U250 111 3012 1950 [([], 4294967295)]) = true := by decide +kernel
theorem s375 : smallC 136 71 360 1 true p375 [([], 4294967295)] PR375 1150 1012 0 U375 111 2940 135484 3529 = true := (and_t.mp ee1012).1
theorem r250_0 : rightsC 71 360 PR250 1150 1094 U250 111 3012 1950 [([], 4294967295)] = true := (and_t.mp ee1012).2
theorem g560_530 : gapC PR560 1150 1149 U560 530 24 = true := by decide +kernel
end N7

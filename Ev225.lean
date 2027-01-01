import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee836 : and (gapC PR612 1150 1224 U612 170 10) (rightsC 71 360 PR329 1150 1058 U329 211 2445 2546 [([], 4294967295)]) = true := by decide +kernel
theorem g612_170 : gapC PR612 1150 1224 U612 170 10 = true := (and_t.mp ee836).1
theorem r329_0 : rightsC 71 360 PR329 1150 1058 U329 211 2445 2546 [([], 4294967295)] = true := (and_t.mp ee836).2
theorem ee496 : and (gapC PR467 1150 1149 U467 395 91) (gapC PR159 1150 1105 U159 828 12) = true := by decide +kernel
theorem g467_395 : gapC PR467 1150 1149 U467 395 91 = true := (and_t.mp ee496).1
theorem g159_828 : gapC PR159 1150 1105 U159 828 12 = true := (and_t.mp ee496).2
theorem ee1003 : and (leftC 71 PR436 1150 1149 U436 1149 [] 2147483647) (rightsC 71 360 PR481 1150 1073 U481 111 2424 174 [([], 4294967295)]) = true := by decide +kernel
theorem l436_0 : leftC 71 PR436 1150 1149 U436 1149 [] 2147483647 = true := (and_t.mp ee1003).1
theorem r481_0 : rightsC 71 360 PR481 1150 1073 U481 111 2424 174 [([], 4294967295)] = true := (and_t.mp ee1003).2
theorem ee611 : and (gapC PR611 1150 1149 U611 240 38) (gapC PR293 1090 1085 U293 799 41) = true := by decide +kernel
theorem g611_240 : gapC PR611 1150 1149 U611 240 38 = true := (and_t.mp ee611).1
theorem g293_799 : gapC PR293 1090 1085 U293 799 41 = true := (and_t.mp ee611).2
theorem g436_492 : gapC PR436 1150 1149 U436 492 122 = true := by decide +kernel
end N7

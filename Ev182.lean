import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee320 : and (gapC PR477 1150 1067 U477 152 162) (leftC 71 PR194 1150 1054 U194 1054 [] 2147483647) = true := by decide +kernel
theorem g477_152 : gapC PR477 1150 1067 U477 152 162 = true := (and_t.mp ee320).1
theorem l194_0 : leftC 71 PR194 1150 1054 U194 1054 [] 2147483647 = true := (and_t.mp ee320).2
theorem ee484 : and (gapC PR215 1066 1065 U215 78 42) (leftC 71 PR607 1150 1108 U607 1108 [] 2147483647) = true := by decide +kernel
theorem g215_78 : gapC PR215 1066 1065 U215 78 42 = true := (and_t.mp ee484).1
theorem l607_0 : leftC 71 PR607 1150 1108 U607 1108 [] 2147483647 = true := (and_t.mp ee484).2
theorem ee591 : and (gapC PR363 1150 1149 U363 36 18) (leftC 71 PR419 1150 1133 U419 1133 [] 2147483647) = true := by decide +kernel
theorem g363_36 : gapC PR363 1150 1149 U363 36 18 = true := (and_t.mp ee591).1
theorem l419_0 : leftC 71 PR419 1150 1133 U419 1133 [] 2147483647 = true := (and_t.mp ee591).2
theorem ee1036 : and (gapC PR612 1150 1224 U612 302 10) (smallC 136 71 360 1 true p76 [([], 4294967295)] PR76 1150 1039 0 U76 140 3434 131721 5019) = true := by decide +kernel
theorem g612_302 : gapC PR612 1150 1224 U612 302 10 = true := (and_t.mp ee1036).1
theorem s76 : smallC 136 71 360 1 true p76 [([], 4294967295)] PR76 1150 1039 0 U76 140 3434 131721 5019 = true := (and_t.mp ee1036).2
theorem g243_0 : gapC PR243 1150 1053 U243 0 367 = true := by decide +kernel
end N7

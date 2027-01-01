import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee279 : and (gapC PR484 1150 1011 U484 0 419) (leftC 71 PR48 1150 962 U48 962 [] 2147483647) = true := by decide +kernel
theorem g484_0 : gapC PR484 1150 1011 U484 0 419 = true := (and_t.mp ee279).1
theorem l48_0 : leftC 71 PR48 1150 962 U48 962 [] 2147483647 = true := (and_t.mp ee279).2
theorem ee470 : and (gapC PR477 1150 1067 U477 314 154) (leftC 71 PR430 1150 979 U430 979 [] 2147483647) = true := by decide +kernel
theorem g477_314 : gapC PR477 1150 1067 U477 314 154 = true := (and_t.mp ee470).1
theorem l430_0 : leftC 71 PR430 1150 979 U430 979 [] 2147483647 = true := (and_t.mp ee470).2
theorem ee1052 : and (rightsC 71 360 PR243 1150 1053 U243 182 2573 3048 [([], 4294967295)]) (rightsC 71 360 PR290 1150 1138 U290 232 2450 890 [([], 4294967295)]) = true := by decide +kernel
theorem r243_0 : rightsC 71 360 PR243 1150 1053 U243 182 2573 3048 [([], 4294967295)] = true := (and_t.mp ee1052).1
theorem r290_0 : rightsC 71 360 PR290 1150 1138 U290 232 2450 890 [([], 4294967295)] = true := (and_t.mp ee1052).2
theorem ee771 : and (gapC PR192 1150 1125 U192 0 840) (leftC 71 PR452 1150 1149 U452 1149 [] 2147483647) = true := by decide +kernel
theorem g192_0 : gapC PR192 1150 1125 U192 0 840 = true := (and_t.mp ee771).1
theorem l452_0 : leftC 71 PR452 1150 1149 U452 1149 [] 2147483647 = true := (and_t.mp ee771).2
theorem g117_0 : gapC PR117 1150 1045 U117 0 664 = true := by decide +kernel
end N7

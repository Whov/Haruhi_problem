import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee439 : and (gapC PR436 1150 1149 U436 300 90) (leftC 71 PR167 1150 1037 U167 1037 [] 2147483647) = true := by decide +kernel
theorem g436_300 : gapC PR436 1150 1149 U436 300 90 = true := (and_t.mp ee439).1
theorem l167_0 : leftC 71 PR167 1150 1037 U167 1037 [] 2147483647 = true := (and_t.mp ee439).2
theorem ee779 : and (gapC PR610 1150 1149 U610 276 14) (rightsC 71 360 PR595 1150 981 U595 161 1870 156 [([], 4294967295)]) = true := by decide +kernel
theorem g610_276 : gapC PR610 1150 1149 U610 276 14 = true := (and_t.mp ee779).1
theorem r595_0 : rightsC 71 360 PR595 1150 981 U595 161 1870 156 [([], 4294967295)] = true := (and_t.mp ee779).2
theorem ee744 : and (gapC PR215 1066 1065 U215 362 4) (rightsC 71 360 PR192 1150 1125 U192 190 3088 3939 [([], 4294967295)]) = true := by decide +kernel
theorem g215_362 : gapC PR215 1066 1065 U215 362 4 = true := (and_t.mp ee744).1
theorem r192_0 : rightsC 71 360 PR192 1150 1125 U192 190 3088 3939 [([], 4294967295)] = true := (and_t.mp ee744).2
theorem ee783 : and (gapC PR612 1150 1224 U612 153 17) (leftC 71 PR458 1150 1042 U458 1042 [] 2147483647) = true := by decide +kernel
theorem g612_153 : gapC PR612 1150 1224 U612 153 17 = true := (and_t.mp ee783).1
theorem l458_0 : leftC 71 PR458 1150 1042 U458 1042 [] 2147483647 = true := (and_t.mp ee783).2
theorem g543_0 : gapC PR543 1150 1058 U543 0 235 = true := by decide +kernel
end N7

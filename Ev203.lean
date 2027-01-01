import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee352 : and (gapC PR132 1150 1104 U132 302 232) (leftC 71 PR72 1150 1033 U72 1033 [] 2147483647) = true := by decide +kernel
theorem g132_302 : gapC PR132 1150 1104 U132 302 232 = true := (and_t.mp ee352).1
theorem l72_0 : leftC 71 PR72 1150 1033 U72 1033 [] 2147483647 = true := (and_t.mp ee352).2
theorem ee441 : and (gapC PR611 1150 1149 U611 170 70) (leftC 71 PR352 1150 1149 U352 1149 [] 2147483647) = true := by decide +kernel
theorem g611_170 : gapC PR611 1150 1149 U611 170 70 = true := (and_t.mp ee441).1
theorem l352_0 : leftC 71 PR352 1150 1149 U352 1149 [] 2147483647 = true := (and_t.mp ee441).2
theorem ee802 : and (gapC PR543 1150 1058 U543 494 346) (rightsC 71 360 PR474 1150 1105 U474 182 3314 4878 [([], 4294967295)]) = true := by decide +kernel
theorem g543_494 : gapC PR543 1150 1058 U543 494 346 = true := (and_t.mp ee802).1
theorem r474_0 : rightsC 71 360 PR474 1150 1105 U474 182 3314 4878 [([], 4294967295)] = true := (and_t.mp ee802).2
theorem ee488 : and (gapC PR135 1150 1149 U135 413 81) (leftC 71 PR201 1150 1040 U201 1040 [] 2147483647) = true := by decide +kernel
theorem g135_413 : gapC PR135 1150 1149 U135 413 81 = true := (and_t.mp ee488).1
theorem l201_0 : leftC 71 PR201 1150 1040 U201 1040 [] 2147483647 = true := (and_t.mp ee488).2
theorem g225_264 : gapC PR225 1150 1142 U225 264 119 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee15 : and (gapC PR271 1150 1066 U271 386 306) (and (leftC 71 PR57 1150 1106 U57 1106 [] 2147483647) (and (leftC 71 PR69 1090 986 U69 986 [] 2147483647) (leftC 71 PR51 1150 1149 U51 1149 [] 2147483647))) = true := by decide +kernel
theorem g271_386 : gapC PR271 1150 1066 U271 386 306 = true := (and_t.mp ee15).1
theorem l57_0 : leftC 71 PR57 1150 1106 U57 1106 [] 2147483647 = true := (and_t.mp (and_t.mp ee15).2).1
theorem l69_0 : leftC 71 PR69 1090 986 U69 986 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp ee15).2).2).1
theorem l51_0 : leftC 71 PR51 1150 1149 U51 1149 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp ee15).2).2).2
theorem ee1017 : and (rightsC 71 360 PR352 1150 1149 U352 219 2743 2570 [([27], 4294967295)]) (rightsC 71 360 PR278 1150 1116 U278 182 2163 4989 [([], 4294967295)]) = true := by decide +kernel
theorem r352_0 : rightsC 71 360 PR352 1150 1149 U352 219 2743 2570 [([27], 4294967295)] = true := (and_t.mp ee1017).1
theorem r278_0 : rightsC 71 360 PR278 1150 1116 U278 182 2163 4989 [([], 4294967295)] = true := (and_t.mp ee1017).2
theorem ee765 : and (gapC PR313 1150 1149 U313 554 286) (gapC PR491 1150 1001 U491 598 242) = true := by decide +kernel
theorem g313_554 : gapC PR313 1150 1149 U313 554 286 = true := (and_t.mp ee765).1
theorem g491_598 : gapC PR491 1150 1001 U491 598 242 = true := (and_t.mp ee765).2
theorem g102_0 : gapC PR102 1150 1149 U102 0 299 = true := by decide +kernel
theorem g293_204 : gapC PR293 1090 1085 U293 204 180 = true := by decide +kernel
end N7

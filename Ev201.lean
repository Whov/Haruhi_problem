import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee269 : and (gapC PR391 1150 1051 U391 0 693) (leftC 71 PR603 1066 952 U603 952 [] 2147483647) = true := by decide +kernel
theorem g391_0 : gapC PR391 1150 1051 U391 0 693 = true := (and_t.mp ee269).1
theorem l603_0 : leftC 71 PR603 1066 952 U603 952 [] 2147483647 = true := (and_t.mp ee269).2
theorem ee338 : and (gapC PR611 1150 1149 U611 314 82) (leftC 71 PR61 1150 1148 U61 1148 [] 2147483647) = true := by decide +kernel
theorem g611_314 : gapC PR611 1150 1149 U611 314 82 = true := (and_t.mp ee338).1
theorem l61_0 : leftC 71 PR61 1150 1148 U61 1148 [] 2147483647 = true := (and_t.mp ee338).2
theorem ee708 : and (gapC PR215 1066 1065 U215 8 16) (gapC PR219 1150 1069 U219 692 148) = true := by decide +kernel
theorem g215_8 : gapC PR215 1066 1065 U215 8 16 = true := (and_t.mp ee708).1
theorem g219_692 : gapC PR219 1150 1069 U219 692 148 = true := (and_t.mp ee708).2
theorem ee1085 : and (smallC 136 71 360 1 true p324 [([], 4294967295)] PR324 1150 1007 0 U324 119 1008 131787 3771) (smallC 136 71 360 1 true p137 [([], 4294967295)] PR137 1150 868 0 U137 119 1471 129851 5568) = true := by decide +kernel
theorem s324 : smallC 136 71 360 1 true p324 [([], 4294967295)] PR324 1150 1007 0 U324 119 1008 131787 3771 = true := (and_t.mp ee1085).1
theorem s137 : smallC 136 71 360 1 true p137 [([], 4294967295)] PR137 1150 868 0 U137 119 1471 129851 5568 = true := (and_t.mp ee1085).2
theorem g373_417 : gapC PR373 1150 1149 U373 417 93 = true := by decide +kernel
end N7

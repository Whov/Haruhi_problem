import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee790 : and (rightsC 71 360 PR428 1150 1128 U428 111 2320 4548 [([29], 4294967295)]) (leftC 71 PR293 1090 1085 U293 1085 [] 2147483647) = true := by decide +kernel
theorem r428_0 : rightsC 71 360 PR428 1150 1128 U428 111 2320 4548 [([29], 4294967295)] = true := (and_t.mp ee790).1
theorem l293_0 : leftC 71 PR293 1090 1085 U293 1085 [] 2147483647 = true := (and_t.mp ee790).2
theorem ee459 : and (gapC PR610 1150 1149 U610 390 9) (leftC 71 PR457 1150 1068 U457 1068 [] 2147483647) = true := by decide +kernel
theorem g610_390 : gapC PR610 1150 1149 U610 390 9 = true := (and_t.mp ee459).1
theorem l457_0 : leftC 71 PR457 1150 1068 U457 1068 [] 2147483647 = true := (and_t.mp ee459).2
theorem ee700 : and (gapC PR215 1066 1065 U215 208 44) (leftC 71 PR477 1150 1067 U477 1067 [] 2147483647) = true := by decide +kernel
theorem g215_208 : gapC PR215 1066 1065 U215 208 44 = true := (and_t.mp ee700).1
theorem l477_0 : leftC 71 PR477 1150 1067 U477 1067 [] 2147483647 = true := (and_t.mp ee700).2
theorem ee798 : and (rightsC 71 360 PR225 1150 1142 U225 140 1653 4022 [([29, 29, 27], 4294967295), ([], 3749707775)]) (rightsC 71 360 PR260 1150 1044 U260 98 1859 1134 [([], 4294967295)]) = true := by decide +kernel
theorem r225_1 : rightsC 71 360 PR225 1150 1142 U225 140 1653 4022 [([29, 29, 27], 4294967295), ([], 3749707775)] = true := (and_t.mp ee798).1
theorem r260_0 : rightsC 71 360 PR260 1150 1044 U260 98 1859 1134 [([], 4294967295)] = true := (and_t.mp ee798).2
theorem g222_552 : gapC PR222 1150 1122 U222 552 118 = true := by decide +kernel
end N7

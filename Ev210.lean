import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee859 : and (rightsC 71 360 PR211 1090 1082 U211 161 1791 1470 [([29], 4294967295)]) (rightsC 71 360 PR63 1150 1149 U63 140 2155 1584 [([], 4294967295)]) = true := by decide +kernel
theorem r211_0 : rightsC 71 360 PR211 1090 1082 U211 161 1791 1470 [([29], 4294967295)] = true := (and_t.mp ee859).1
theorem r63_0 : rightsC 71 360 PR63 1150 1149 U63 140 2155 1584 [([], 4294967295)] = true := (and_t.mp ee859).2
theorem ee578 : and (gapC PR61 1150 1148 U61 408 80) (leftC 71 PR182 1150 1107 U182 1107 [] 2147483647) = true := by decide +kernel
theorem g61_408 : gapC PR61 1150 1148 U61 408 80 = true := (and_t.mp ee578).1
theorem l182_0 : leftC 71 PR182 1150 1107 U182 1107 [] 2147483647 = true := (and_t.mp ee578).2
theorem ee766 : and (gapC PR363 1150 1149 U363 54 30) (rightsC 71 360 PR373 1150 1149 U373 182 1584 1046 [([], 4294967295)]) = true := by decide +kernel
theorem g363_54 : gapC PR363 1150 1149 U363 54 30 = true := (and_t.mp ee766).1
theorem r373_0 : rightsC 71 360 PR373 1150 1149 U373 182 1584 1046 [([], 4294967295)] = true := (and_t.mp ee766).2
theorem ee509 : and (smallC 136 71 360 1 true p13 [([], 4294967295)] PR13 1150 1072 0 U13 198 3410 130222 1951) (leftC 71 PR214 1150 1076 U214 1076 [] 2147483647) = true := by decide +kernel
theorem s13 : smallC 136 71 360 1 true p13 [([], 4294967295)] PR13 1150 1072 0 U13 198 3410 130222 1951 = true := (and_t.mp ee509).1
theorem l214_0 : leftC 71 PR214 1150 1076 U214 1076 [] 2147483647 = true := (and_t.mp ee509).2
theorem g84_433 : gapC PR84 1150 1143 U84 433 407 = true := by decide +kernel
end N7

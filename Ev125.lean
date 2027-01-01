import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee176 : and (gapC PR365 1150 1096 U365 126 164) (leftC 71 PR254 1150 1020 U254 1020 [] 2147483647) = true := by decide +kernel
theorem g365_126 : gapC PR365 1150 1096 U365 126 164 = true := (and_t.mp ee176).1
theorem l254_0 : leftC 71 PR254 1150 1020 U254 1020 [] 2147483647 = true := (and_t.mp ee176).2
theorem ee983 : and (rightsC 71 360 PR239 1150 1123 U239 190 1912 986 [([29], 4294967295)]) (rightsC 71 360 PR609 1150 1018 U609 211 1812 914 [([], 4294967295)]) = true := by decide +kernel
theorem r239_1 : rightsC 71 360 PR239 1150 1123 U239 190 1912 986 [([29], 4294967295)] = true := (and_t.mp ee983).1
theorem r609_0 : rightsC 71 360 PR609 1150 1018 U609 211 1812 914 [([], 4294967295)] = true := (and_t.mp ee983).2
theorem ee725 : and (gapC PR18 1150 989 U18 0 840) (gapC PR271 1150 1066 U271 692 148) = true := by decide +kernel
theorem g18_0 : gapC PR18 1150 989 U18 0 840 = true := (and_t.mp ee725).1
theorem g271_692 : gapC PR271 1150 1066 U271 692 148 = true := (and_t.mp ee725).2
theorem ee996 : and (gapC PR125 1150 1084 U125 534 306) (rightsC 71 360 PR269 1150 1125 U269 161 1968 1584 [([], 4294967295)]) = true := by decide +kernel
theorem g125_534 : gapC PR125 1150 1084 U125 534 306 = true := (and_t.mp ee996).1
theorem r269_0 : rightsC 71 360 PR269 1150 1125 U269 161 1968 1584 [([], 4294967295)] = true := (and_t.mp ee996).2
theorem g28_0 : gapC PR28 1150 1149 U28 0 252 = true := by decide +kernel
end N7

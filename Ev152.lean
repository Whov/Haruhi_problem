import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee424 : and (gapC PR610 1150 1149 U610 290 11) (leftC 71 PR454 1150 1059 U454 1059 [] 2147483647) = true := by decide +kernel
theorem g610_290 : gapC PR610 1150 1149 U610 290 11 = true := (and_t.mp ee424).1
theorem l454_0 : leftC 71 PR454 1150 1059 U454 1059 [] 2147483647 = true := (and_t.mp ee424).2
theorem ee449 : and (gapC PR124 1150 1146 U124 408 110) (leftC 71 PR403 1150 1026 U403 1026 [] 2147483647) = true := by decide +kernel
theorem g124_408 : gapC PR124 1150 1146 U124 408 110 = true := (and_t.mp ee449).1
theorem l403_0 : leftC 71 PR403 1150 1026 U403 1026 [] 2147483647 = true := (and_t.mp ee449).2
theorem ee1001 : and (rightsC 71 360 PR415 1150 1149 U415 182 1476 1956 [([29], 4294967295)]) (gapR PR610 1150 1149 U610 24 55) = true := by decide +kernel
theorem r415_0 : rightsC 71 360 PR415 1150 1149 U415 182 1476 1956 [([29], 4294967295)] = true := (and_t.mp ee1001).1
theorem g610_24 : gapR PR610 1150 1149 U610 24 55 = true := (and_t.mp ee1001).2
theorem ee564 : and (gapC PR582 1150 1053 U582 0 840) (gapC PR521 1150 1068 U521 814 26) = true := by decide +kernel
theorem g582_0 : gapC PR582 1150 1053 U582 0 840 = true := (and_t.mp ee564).1
theorem g521_814 : gapC PR521 1150 1068 U521 814 26 = true := (and_t.mp ee564).2
theorem g607_0 : gapC PR607 1150 1108 U607 0 166 = true := by decide +kernel
end N7

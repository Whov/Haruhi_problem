import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee10 : and (gapC PR63 1150 1149 U63 0 469) (and (leftC 71 PR570 1150 1149 U570 1149 [] 2147483647) (gapP PR215 1066 1065 U215 152 4 [] 1610612735)) = true := by decide +kernel
theorem g63_0 : gapC PR63 1150 1149 U63 0 469 = true := (and_t.mp ee10).1
theorem l570_0 : leftC 71 PR570 1150 1149 U570 1149 [] 2147483647 = true := (and_t.mp (and_t.mp ee10).2).1
theorem g215_152_4_0 : gapP PR215 1066 1065 U215 152 4 [] 1610612735 = true := (and_t.mp (and_t.mp ee10).2).2
theorem ee503 : and (gapC PR373 1150 1149 U373 184 112) (leftC 71 PR444 1150 1087 U444 1087 [] 2147483647) = true := by decide +kernel
theorem g373_184 : gapC PR373 1150 1149 U373 184 112 = true := (and_t.mp ee503).1
theorem l444_0 : leftC 71 PR444 1150 1087 U444 1087 [] 2147483647 = true := (and_t.mp ee503).2
theorem ee1029 : and (rightsC 71 360 PR415 1150 1149 U415 182 1476 1956 [([], 3758096383)]) (rightsC 71 360 PR276 1150 1059 U276 111 3164 2166 [([], 4294967295)]) = true := by decide +kernel
theorem r415_1 : rightsC 71 360 PR415 1150 1149 U415 182 1476 1956 [([], 3758096383)] = true := (and_t.mp ee1029).1
theorem r276_0 : rightsC 71 360 PR276 1150 1059 U276 111 3164 2166 [([], 4294967295)] = true := (and_t.mp ee1029).2
theorem g551_294 : gapC PR551 1150 1016 U551 294 416 = true := by decide +kernel
theorem g456_0 : gapC PR456 1150 1043 U456 0 538 = true := by decide +kernel
theorem r507_0 : rightsC 71 360 PR507 1150 1058 U507 232 1762 1682 [([], 4294967295)] = true := by decide +kernel
end N7

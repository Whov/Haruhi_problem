import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee18 : and (gapC PR254 1150 1020 U254 0 684) (and (leftC 71 PR599 1150 1144 U599 1144 [] 2147483647) (and (leftC 71 PR63 1150 1149 U63 1149 [] 2147483647) (and (leftC 71 PR78 1150 1147 U78 1147 [] 2147483647) (and (leftC 71 PR81 1066 1064 U81 1064 [] 2147483647) (gapP PR610 1150 1149 U610 486 4 [] 1610612735))))) = true := by decide +kernel
theorem g254_0 : gapC PR254 1150 1020 U254 0 684 = true := (and_t.mp ee18).1
theorem l599_0 : leftC 71 PR599 1150 1144 U599 1144 [] 2147483647 = true := (and_t.mp (and_t.mp ee18).2).1
theorem l63_0 : leftC 71 PR63 1150 1149 U63 1149 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp ee18).2).2).1
theorem l78_0 : leftC 71 PR78 1150 1147 U78 1147 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee18).2).2).2).1
theorem l81_0 : leftC 71 PR81 1066 1064 U81 1064 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee18).2).2).2).2).1
theorem g610_486_4_0 : gapP PR610 1150 1149 U610 486 4 [] 1610612735 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee18).2).2).2).2).2
theorem ee298 : and (gapC PR136 1150 1108 U136 0 175) (leftC 71 PR594 1150 1042 U594 1042 [] 2147483647) = true := by decide +kernel
theorem g136_0 : gapC PR136 1150 1108 U136 0 175 = true := (and_t.mp ee298).1
theorem l594_0 : leftC 71 PR594 1150 1042 U594 1042 [] 2147483647 = true := (and_t.mp ee298).2
theorem ee735 : and (gapC PR215 1066 1065 U215 56 6) (rightsC 71 360 PR317 1150 1026 U317 98 2008 1974 [([], 4294967295)]) = true := by decide +kernel
theorem g215_56 : gapC PR215 1066 1065 U215 56 6 = true := (and_t.mp ee735).1
theorem r317_0 : rightsC 71 360 PR317 1150 1026 U317 98 2008 1974 [([], 4294967295)] = true := (and_t.mp ee735).2
theorem g164_362 : gapC PR164 1150 1097 U164 362 390 = true := by decide +kernel
theorem g61_0 : gapC PR61 1150 1148 U61 0 62 = true := by decide +kernel
end N7

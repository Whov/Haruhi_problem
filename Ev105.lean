import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1128 : and (rightsC 71 360 PR379 1150 1077 U379 140 2018 804 [([], 4294967295)]) (and (gapC PR387 1150 1081 U387 534 306) (rightsC 71 360 PR576 1150 1008 U576 111 1907 248 [([], 4294967295)])) = true := by decide +kernel
theorem r379_0 : rightsC 71 360 PR379 1150 1077 U379 140 2018 804 [([], 4294967295)] = true := (and_t.mp ee1128).1
theorem g387_534 : gapC PR387 1150 1081 U387 534 306 = true := (and_t.mp (and_t.mp ee1128).2).1
theorem r576_0 : rightsC 71 360 PR576 1150 1008 U576 111 1907 248 [([], 4294967295)] = true := (and_t.mp (and_t.mp ee1128).2).2
theorem ee554 : and (rightsC 71 360 PR306 1150 1144 U306 161 2168 1262 [([], 4294967295)]) (gapC PR28 1150 1149 U28 819 21) = true := by decide +kernel
theorem r306_0 : rightsC 71 360 PR306 1150 1144 U306 161 2168 1262 [([], 4294967295)] = true := (and_t.mp ee554).1
theorem g28_819 : gapC PR28 1150 1149 U28 819 21 = true := (and_t.mp ee554).2
theorem ee504 : and (gapC PR415 1150 1149 U415 0 60) (leftC 71 PR520 1150 1042 U520 1042 [] 2147483647) = true := by decide +kernel
theorem g415_0 : gapC PR415 1150 1149 U415 0 60 = true := (and_t.mp ee504).1
theorem l520_0 : leftC 71 PR520 1150 1042 U520 1042 [] 2147483647 = true := (and_t.mp ee504).2
theorem g494_0 : gapC PR494 1150 1075 U494 0 537 = true := by decide +kernel
theorem g306_0 : gapC PR306 1150 1144 U306 0 264 = true := by decide +kernel
theorem g413_0 : gapC PR413 1150 1012 U413 0 840 = true := by decide +kernel
end N7

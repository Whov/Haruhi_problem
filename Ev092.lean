import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1136 : and (rightsC 71 360 PR539 1150 1052 U539 182 1936 4697 [([], 4294967295)]) (and (gapC PR14 1150 1076 U14 644 196) (and (smallC 136 71 360 1 true p54 [([], 4294967295)] PR54 1150 909 0 U54 135 87 127006 1554) (smallC 136 71 360 1 true p489 [([], 4294967295)] PR489 1150 909 0 U489 135 87 127006 1554))) = true := by decide +kernel
theorem r539_0 : rightsC 71 360 PR539 1150 1052 U539 182 1936 4697 [([], 4294967295)] = true := (and_t.mp ee1136).1
theorem g14_644 : gapC PR14 1150 1076 U14 644 196 = true := (and_t.mp (and_t.mp ee1136).2).1
theorem s54 : smallC 136 71 360 1 true p54 [([], 4294967295)] PR54 1150 909 0 U54 135 87 127006 1554 = true := (and_t.mp (and_t.mp (and_t.mp ee1136).2).2).1
theorem s489 : smallC 136 71 360 1 true p489 [([], 4294967295)] PR489 1150 909 0 U489 135 87 127006 1554 = true := (and_t.mp (and_t.mp (and_t.mp ee1136).2).2).2
theorem ee528 : and (gapC PR560 1150 1149 U560 324 42) (leftC 71 PR373 1150 1149 U373 1149 [] 2147483647) = true := by decide +kernel
theorem g560_324 : gapC PR560 1150 1149 U560 324 42 = true := (and_t.mp ee528).1
theorem l373_0 : leftC 71 PR373 1150 1149 U373 1149 [] 2147483647 = true := (and_t.mp ee528).2
theorem ee673 : and (smallC 136 71 360 1 true p212 [([], 4294967295)] PR212 1150 1128 0 U212 48 536 132331 3348) (leftC 71 PR132 1150 1104 U132 1104 [] 2147483647) = true := by decide +kernel
theorem s212 : smallC 136 71 360 1 true p212 [([], 4294967295)] PR212 1150 1128 0 U212 48 536 132331 3348 = true := (and_t.mp ee673).1
theorem l132_0 : leftC 71 PR132 1150 1104 U132 1104 [] 2147483647 = true := (and_t.mp ee673).2
theorem g576_0 : gapC PR576 1150 1008 U576 0 486 = true := by decide +kernel
theorem g261_0 : gapC PR261 1150 1026 U261 0 624 = true := by decide +kernel
theorem g416_326 : gapC PR416 1150 1149 U416 326 88 = true := by decide +kernel
end N7

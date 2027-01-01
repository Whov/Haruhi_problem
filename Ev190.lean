import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee516 : and (gapC PR313 1150 1149 U313 0 132) (leftC 71 PR192 1150 1125 U192 1125 [] 2147483647) = true := by decide +kernel
theorem g313_0 : gapC PR313 1150 1149 U313 0 132 = true := (and_t.mp ee516).1
theorem l192_0 : leftC 71 PR192 1150 1125 U192 1125 [] 2147483647 = true := (and_t.mp ee516).2
theorem ee490 : and (gapC PR325 1150 1096 U325 0 270) (gapC PR560 1150 1149 U560 829 11) = true := by decide +kernel
theorem g325_0 : gapC PR325 1150 1096 U325 0 270 = true := (and_t.mp ee490).1
theorem g560_829 : gapC PR560 1150 1149 U560 829 11 = true := (and_t.mp ee490).2
theorem ee600 : and (gapC PR415 1150 1149 U415 144 104) (leftC 71 PR145 1150 1066 U145 1066 [] 2147483647) = true := by decide +kernel
theorem g415_144 : gapC PR415 1150 1149 U415 144 104 = true := (and_t.mp ee600).1
theorem l145_0 : leftC 71 PR145 1150 1066 U145 1066 [] 2147483647 = true := (and_t.mp ee600).2
theorem ee992 : and (rightsC 71 360 PR197 1150 1086 U197 169 2016 391 [([], 4294967295)]) (rightsC 71 360 PR109 1090 988 U109 211 2170 4688 [([], 4294967295)]) = true := by decide +kernel
theorem r197_0 : rightsC 71 360 PR197 1150 1086 U197 169 2016 391 [([], 4294967295)] = true := (and_t.mp ee992).1
theorem r109_0 : rightsC 71 360 PR109 1090 988 U109 211 2170 4688 [([], 4294967295)] = true := (and_t.mp ee992).2
theorem g452_414 : gapC PR452 1150 1149 U452 414 161 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee400 : and (gapC PR75 1150 1149 U75 472 333) (leftC 71 PR407 1150 941 U407 941 [] 2147483647) = true := by decide +kernel
theorem g75_472 : gapC PR75 1150 1149 U75 472 333 = true := (and_t.mp ee400).1
theorem l407_0 : leftC 71 PR407 1150 941 U407 941 [] 2147483647 = true := (and_t.mp ee400).2
theorem ee816 : and (gapC PR215 1066 1065 U215 510 8) (rightsC 71 360 PR223 1150 1085 U223 190 3371 290 [([], 4294967295)]) = true := by decide +kernel
theorem g215_510 : gapC PR215 1066 1065 U215 510 8 = true := (and_t.mp ee816).1
theorem r223_0 : rightsC 71 360 PR223 1150 1085 U223 190 3371 290 [([], 4294967295)] = true := (and_t.mp ee816).2
theorem ee935 : and (gapC PR455 1150 1106 U455 378 462) (smallC 136 71 360 1 true p504 [([], 4294967295)] PR504 1150 863 0 U504 119 1130 130308 5106) = true := by decide +kernel
theorem g455_378 : gapC PR455 1150 1106 U455 378 462 = true := (and_t.mp ee935).1
theorem s504 : smallC 136 71 360 1 true p504 [([], 4294967295)] PR504 1150 863 0 U504 119 1130 130308 5106 = true := (and_t.mp ee935).2
theorem ee918 : and (gapC PR109 1090 988 U109 378 462) (rightsC 71 360 PR254 1150 1020 U254 169 1932 391 [([], 4294967295)]) = true := by decide +kernel
theorem g109_378 : gapC PR109 1090 988 U109 378 462 = true := (and_t.mp ee918).1
theorem r254_0 : rightsC 71 360 PR254 1150 1020 U254 169 1932 391 [([], 4294967295)] = true := (and_t.mp ee918).2
theorem g610_436 : gapC PR610 1150 1149 U610 436 33 = true := by decide +kernel
end N7

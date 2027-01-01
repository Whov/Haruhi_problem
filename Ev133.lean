import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee417 : and (gapC PR124 1150 1146 U124 152 90) (rightsC 71 360 PR52 1150 1149 U52 140 1346 1970 [([], 4294967295)]) = true := by decide +kernel
theorem g124_152 : gapC PR124 1150 1146 U124 152 90 = true := (and_t.mp ee417).1
theorem r52_0 : rightsC 71 360 PR52 1150 1149 U52 140 1346 1970 [([], 4294967295)] = true := (and_t.mp ee417).2
theorem ee305 : and (gapC PR452 1150 1149 U452 247 167) (leftC 71 PR362 982 944 U362 944 [] 2147483647) = true := by decide +kernel
theorem g452_247 : gapC PR452 1150 1149 U452 247 167 = true := (and_t.mp ee305).1
theorem l362_0 : leftC 71 PR362 982 944 U362 944 [] 2147483647 = true := (and_t.mp ee305).2
theorem ee904 : and (rightsC 71 360 PR332 1150 1099 U332 161 2192 894 [([], 4294967295)]) (rightsC 71 360 PR207 1150 983 U207 98 2730 4022 [([], 4294967295)]) = true := by decide +kernel
theorem r332_0 : rightsC 71 360 PR332 1150 1099 U332 161 2192 894 [([], 4294967295)] = true := (and_t.mp ee904).1
theorem r207_0 : rightsC 71 360 PR207 1150 983 U207 98 2730 4022 [([], 4294967295)] = true := (and_t.mp ee904).2
theorem ee1120 : and (rightsC 71 360 PR579 1150 1070 U579 182 1895 4775 [([], 4294967295)]) (rightsC 71 360 PR263 1150 1109 U263 119 1514 1122 [([], 4294967295)]) = true := by decide +kernel
theorem r579_0 : rightsC 71 360 PR579 1150 1070 U579 182 1895 4775 [([], 4294967295)] = true := (and_t.mp ee1120).1
theorem r263_0 : rightsC 71 360 PR263 1150 1109 U263 119 1514 1122 [([], 4294967295)] = true := (and_t.mp ee1120).2
theorem g224_0 : gapC PR224 1150 1117 U224 0 432 = true := by decide +kernel
theorem g215_168 : gapC PR215 1066 1065 U215 168 6 = true := by decide +kernel
end N7

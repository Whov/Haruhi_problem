import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee19 : and (gapC PR52 1150 1149 U52 396 195) (and (leftC 71 PR82 1150 1148 U82 1148 [] 2147483647) (and (leftC 71 PR84 1150 1143 U84 1143 [] 2147483647) (and (leftC 71 PR87 1150 1146 U87 1146 [] 2147483647) (and (leftC 71 PR92 1150 1062 U92 1062 [] 2147483647) (and (leftC 71 PR97 1150 1149 U97 1149 [] 2147483647) (and (leftC 71 PR462 1066 1063 U462 1063 [] 2147483647) (leftC 71 PR551 1150 1016 U551 1016 [] 2147483647))))))) = true := by decide +kernel
theorem g52_396 : gapC PR52 1150 1149 U52 396 195 = true := (and_t.mp ee19).1
theorem l82_0 : leftC 71 PR82 1150 1148 U82 1148 [] 2147483647 = true := (and_t.mp (and_t.mp ee19).2).1
theorem l84_0 : leftC 71 PR84 1150 1143 U84 1143 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp ee19).2).2).1
theorem l87_0 : leftC 71 PR87 1150 1146 U87 1146 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee19).2).2).2).1
theorem l92_0 : leftC 71 PR92 1150 1062 U92 1062 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee19).2).2).2).2).1
theorem l97_0 : leftC 71 PR97 1150 1149 U97 1149 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee19).2).2).2).2).2).1
theorem l462_0 : leftC 71 PR462 1066 1063 U462 1063 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee19).2).2).2).2).2).2).1
theorem l551_0 : leftC 71 PR551 1150 1016 U551 1016 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee19).2).2).2).2).2).2).2
theorem ee801 : and (smallC 136 71 360 1 true p381 [([], 4294967295)] PR381 1150 977 0 U381 190 1278 133128 2400) (smallC 136 71 360 1 true p158 [([], 4294967295)] PR158 1066 780 0 U158 214 4948 112454 3455) = true := by decide +kernel
theorem s381 : smallC 136 71 360 1 true p381 [([], 4294967295)] PR381 1150 977 0 U381 190 1278 133128 2400 = true := (and_t.mp ee801).1
theorem s158 : smallC 136 71 360 1 true p158 [([], 4294967295)] PR158 1066 780 0 U158 214 4948 112454 3455 = true := (and_t.mp ee801).2
theorem ee1063 : and (smallC 136 71 360 1 true p120 [([], 4294967295)] PR120 1150 894 0 U120 177 4106 128306 2539) (smallC 136 71 360 1 true p371 [([], 4294967295)] PR371 1150 861 0 U371 211 1283 132918 3644) = true := by decide +kernel
theorem s120 : smallC 136 71 360 1 true p120 [([], 4294967295)] PR120 1150 894 0 U120 177 4106 128306 2539 = true := (and_t.mp ee1063).1
theorem s371 : smallC 136 71 360 1 true p371 [([], 4294967295)] PR371 1150 861 0 U371 211 1283 132918 3644 = true := (and_t.mp ee1063).2
theorem g608_326 : gapC PR608 1150 1034 U608 326 318 = true := by decide +kernel
theorem g611_278 : gapC PR611 1150 1149 U611 278 36 = true := by decide +kernel
end N7

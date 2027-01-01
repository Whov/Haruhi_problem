import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee44 : and (gapC PR307 1150 1082 U307 0 496) (leftC 71 PR9 1150 998 U9 998 [] 2147483647) = true := by decide +kernel
theorem g307_0 : gapC PR307 1150 1082 U307 0 496 = true := (and_t.mp ee44).1
theorem l9_0 : leftC 71 PR9 1150 998 U9 998 [] 2147483647 = true := (and_t.mp ee44).2
theorem ee609 : and (rightsC 71 360 PR67 1150 1100 U67 182 2203 3048 [([], 4294967295)]) (smallC 136 71 360 1 true p564 [([], 4294967295)] PR564 1150 986 0 U564 383 185 102380 957) = true := by decide +kernel
theorem r67_0 : rightsC 71 360 PR67 1150 1100 U67 182 2203 3048 [([], 4294967295)] = true := (and_t.mp ee609).1
theorem s564 : smallC 136 71 360 1 true p564 [([], 4294967295)] PR564 1150 986 0 U564 383 185 102380 957 = true := (and_t.mp ee609).2
theorem ee659 : and (gapC PR610 1150 1149 U610 348 20) (leftC 71 PR272 1150 1091 U272 1091 [] 2147483647) = true := by decide +kernel
theorem g610_348 : gapC PR610 1150 1149 U610 348 20 = true := (and_t.mp ee659).1
theorem l272_0 : leftC 71 PR272 1150 1091 U272 1091 [] 2147483647 = true := (and_t.mp ee659).2
theorem ee1019 : and (gapC PR215 1066 1065 U215 536 16) (leftC 71 PR610 1150 1149 U610 1149 [] 2147483647) = true := by decide +kernel
theorem g215_536 : gapC PR215 1066 1065 U215 536 16 = true := (and_t.mp ee1019).1
theorem l610_0 : leftC 71 PR610 1150 1149 U610 1149 [] 2147483647 = true := (and_t.mp ee1019).2
theorem g362_0 : gapC PR362 982 944 U362 0 564 = true := by decide +kernel
end N7

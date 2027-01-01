import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee13 : and (gapC PR138 1150 986 U138 0 535) (and (leftC 71 PR428 1150 1128 U428 1128 [] 2147483647) (leftC 71 PR399 1150 1148 U399 1148 [] 2147483647)) = true := by decide +kernel
theorem g138_0 : gapC PR138 1150 986 U138 0 535 = true := (and_t.mp ee13).1
theorem l428_0 : leftC 71 PR428 1150 1128 U428 1128 [] 2147483647 = true := (and_t.mp (and_t.mp ee13).2).1
theorem l399_0 : leftC 71 PR399 1150 1148 U399 1148 [] 2147483647 = true := (and_t.mp (and_t.mp ee13).2).2
theorem ee751 : and (gapC PR416 1150 1149 U416 86 58) (rightsC 71 360 PR149 1150 1148 U149 111 2303 1614 [([], 3758096383)]) = true := by decide +kernel
theorem g416_86 : gapC PR416 1150 1149 U416 86 58 = true := (and_t.mp ee751).1
theorem r149_1 : rightsC 71 360 PR149 1150 1148 U149 111 2303 1614 [([], 3758096383)] = true := (and_t.mp ee751).2
theorem ee827 : and (gapC PR524 1150 1100 U524 396 444) (gapC PR529 1150 1095 U529 612 228) = true := by decide +kernel
theorem g524_396 : gapC PR524 1150 1100 U524 396 444 = true := (and_t.mp ee827).1
theorem g529_612 : gapC PR529 1150 1095 U529 612 228 = true := (and_t.mp ee827).2
theorem g222_111 : gapC PR222 1150 1122 U222 111 107 = true := by decide +kernel
theorem g438_302 : gapC PR438 1090 993 U438 302 241 = true := by decide +kernel
theorem s369 : smallC 136 71 360 1 true p369 [([], 4294967295)] PR369 1150 987 0 U369 140 806 134653 2035 = true := by decide +kernel
end N7

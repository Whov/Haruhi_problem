import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee2 : and (gapC PR533 1150 1066 U533 0 159) (leftC 71 PR391 1150 1051 U391 1051 [] 2147483647) = true := by decide +kernel
theorem g533_0 : gapC PR533 1150 1066 U533 0 159 = true := (and_t.mp ee2).1
theorem l391_0 : leftC 71 PR391 1150 1051 U391 1051 [] 2147483647 = true := (and_t.mp ee2).2
theorem ee281 : and (gapC PR328 1150 1103 U328 156 190) (leftC 71 PR15 1150 1034 U15 1034 [] 2147483647) = true := by decide +kernel
theorem g328_156 : gapC PR328 1150 1103 U328 156 190 = true := (and_t.mp ee281).1
theorem l15_0 : leftC 71 PR15 1150 1034 U15 1034 [] 2147483647 = true := (and_t.mp ee281).2
theorem ee958 : and (rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([25, 29, 29, 29, 27, 29, 29, 27], 4294967295)]) (smallC 136 71 360 1 true p605 [([], 4294967295)] PR605 1150 884 0 U605 198 2680 129217 2768) = true := by decide +kernel
theorem r135_7 : rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([25, 29, 29, 29, 27, 29, 29, 27], 4294967295)] = true := (and_t.mp ee958).1
theorem s605 : smallC 136 71 360 1 true p605 [([], 4294967295)] PR605 1150 884 0 U605 198 2680 129217 2768 = true := (and_t.mp ee958).2
theorem ee565 : and (gapC PR397 1150 955 U397 0 840) (rightsC 71 360 PR462 1066 1063 U462 235 1740 158 [([], 4294967295)]) = true := by decide +kernel
theorem g397_0 : gapC PR397 1150 955 U397 0 840 = true := (and_t.mp ee565).1
theorem r462_0 : rightsC 71 360 PR462 1066 1063 U462 235 1740 158 [([], 4294967295)] = true := (and_t.mp ee565).2
theorem g218_0 : gapC PR218 1150 1137 U218 0 391 = true := by decide +kernel
end N7

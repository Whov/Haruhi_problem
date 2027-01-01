import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee522 : and (rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([27], 3623877631), ([26, 29], 3758096383)]) (leftC 71 PR11 1150 1111 U11 1111 [] 2147483647) = true := by decide +kernel
theorem r135_1 : rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([27], 3623877631), ([26, 29], 3758096383)] = true := (and_t.mp ee522).1
theorem l11_0 : leftC 71 PR11 1150 1111 U11 1111 [] 2147483647 = true := (and_t.mp ee522).2
theorem ee500 : and (gapC PR611 1150 1149 U611 78 54) (leftC 71 PR180 1150 1038 U180 1038 [] 2147483647) = true := by decide +kernel
theorem g611_78 : gapC PR611 1150 1149 U611 78 54 = true := (and_t.mp ee500).1
theorem l180_0 : leftC 71 PR180 1150 1038 U180 1038 [] 2147483647 = true := (and_t.mp ee500).2
theorem ee795 : and (smallC 136 71 360 1 true p131 [([], 4294967295)] PR131 1150 964 0 U131 156 3074 127163 2602) (rightsC 71 360 PR407 1150 941 U407 111 2319 3036 [([], 4294967295)]) = true := by decide +kernel
theorem s131 : smallC 136 71 360 1 true p131 [([], 4294967295)] PR131 1150 964 0 U131 156 3074 127163 2602 = true := (and_t.mp ee795).1
theorem r407_0 : rightsC 71 360 PR407 1150 941 U407 111 2319 3036 [([], 4294967295)] = true := (and_t.mp ee795).2
theorem ee878 : and (gapC PR294 1150 1129 U294 0 840) (rightsC 71 360 PR391 1150 1051 U391 161 1989 327 [([], 4294967295)]) = true := by decide +kernel
theorem g294_0 : gapC PR294 1150 1129 U294 0 840 = true := (and_t.mp ee878).1
theorem r391_0 : rightsC 71 360 PR391 1150 1051 U391 161 1989 327 [([], 4294967295)] = true := (and_t.mp ee878).2
theorem g75_296 : gapC PR75 1150 1149 U75 296 176 = true := by decide +kernel
end N7

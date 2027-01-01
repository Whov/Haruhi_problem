import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1071 : and (smallC 136 71 360 1 true p68 [([], 4294967295)] PR68 1150 895 0 U68 127 2606 130169 1827) (rightsC 71 360 PR421 1150 1046 U421 111 2106 134 [([], 4294967295)]) = true := by decide +kernel
theorem s68 : smallC 136 71 360 1 true p68 [([], 4294967295)] PR68 1150 895 0 U68 127 2606 130169 1827 = true := (and_t.mp ee1071).1
theorem r421_0 : rightsC 71 360 PR421 1150 1046 U421 111 2106 134 [([], 4294967295)] = true := (and_t.mp ee1071).2
theorem ee913 : and (gapC PR612 1150 1224 U612 294 8) (rightsC 71 360 PR600 1150 991 U600 182 1977 421 [([], 4294967295)]) = true := by decide +kernel
theorem g612_294 : gapC PR612 1150 1224 U612 294 8 = true := (and_t.mp ee913).1
theorem r600_0 : rightsC 71 360 PR600 1150 991 U600 182 1977 421 [([], 4294967295)] = true := (and_t.mp ee913).2
theorem ee860 : and (smallC 136 71 360 1 true p398 [([], 4294967295)] PR398 1150 976 0 U398 140 327 133937 2740) (rightsC 71 360 PR388 1150 1124 U388 161 2030 327 [([], 4294967295)]) = true := by decide +kernel
theorem s398 : smallC 136 71 360 1 true p398 [([], 4294967295)] PR398 1150 976 0 U398 140 327 133937 2740 = true := (and_t.mp ee860).1
theorem r388_0 : rightsC 71 360 PR388 1150 1124 U388 161 2030 327 [([], 4294967295)] = true := (and_t.mp ee860).2
theorem ee561 : and (rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([27, 29], 3758096383), ([25, 29, 29], 3758096383)]) (leftC 71 PR307 1150 1082 U307 1082 [] 2147483647) = true := by decide +kernel
theorem r135_10 : rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([27, 29], 3758096383), ([25, 29, 29], 3758096383)] = true := (and_t.mp ee561).1
theorem l307_0 : leftC 71 PR307 1150 1082 U307 1082 [] 2147483647 = true := (and_t.mp ee561).2
theorem g67_261 : gapC PR67 1150 1100 U67 261 243 = true := by decide +kernel
end N7

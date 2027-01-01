import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee311 : and (gapC PR520 1150 1042 U520 0 782) (leftC 71 PR228 1150 1025 U228 1025 [] 2147483647) = true := by decide +kernel
theorem g520_0 : gapC PR520 1150 1042 U520 0 782 = true := (and_t.mp ee311).1
theorem l228_0 : leftC 71 PR228 1150 1025 U228 1025 [] 2147483647 = true := (and_t.mp ee311).2
theorem ee378 : and (gapC PR570 1150 1149 U570 541 48) (leftC 71 PR177 1150 1024 U177 1024 [] 2147483647) = true := by decide +kernel
theorem g570_541 : gapC PR570 1150 1149 U570 541 48 = true := (and_t.mp ee378).1
theorem l177_0 : leftC 71 PR177 1150 1024 U177 1024 [] 2147483647 = true := (and_t.mp ee378).2
theorem ee757 : and (smallC 136 71 360 1 true p187 [([], 3690987519), ([26], 3758096383), ([26, 29], 3758096383), ([26, 29, 29], 4160749567), ([29], 4093640703), ([29, 27], 3758096383)] PR187 832 637 0 U187 190 936 95813 2169) (leftC 71 PR149 1150 1148 U149 1148 [] 2147483647) = true := by decide +kernel
theorem s187 : smallC 136 71 360 1 true p187 [([], 3690987519), ([26], 3758096383), ([26, 29], 3758096383), ([26, 29, 29], 4160749567), ([29], 4093640703), ([29, 27], 3758096383)] PR187 832 637 0 U187 190 936 95813 2169 = true := (and_t.mp ee757).1
theorem l149_0 : leftC 71 PR149 1150 1148 U149 1148 [] 2147483647 = true := (and_t.mp ee757).2
theorem ee967 : and (rightsC 71 360 PR450 1150 1123 U450 182 2677 3174 [([], 4294967295)]) (rightsC 71 360 PR309 1150 1071 U309 182 4212 3174 [([], 4294967295)]) = true := by decide +kernel
theorem r450_0 : rightsC 71 360 PR450 1150 1123 U450 182 2677 3174 [([], 4294967295)] = true := (and_t.mp ee967).1
theorem r309_0 : rightsC 71 360 PR309 1150 1071 U309 182 4212 3174 [([], 4294967295)] = true := (and_t.mp ee967).2
theorem g305_0 : gapC PR305 1150 1129 U305 0 314 = true := by decide +kernel
end N7

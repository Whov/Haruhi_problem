import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee337 : and (gapC PR262 1150 1007 U262 0 840) (leftC 71 PR384 1150 1087 U384 1087 [] 2147483647) = true := by decide +kernel
theorem g262_0 : gapC PR262 1150 1007 U262 0 840 = true := (and_t.mp ee337).1
theorem l384_0 : leftC 71 PR384 1150 1087 U384 1087 [] 2147483647 = true := (and_t.mp ee337).2
theorem ee1047 : and (gapC PR612 1150 1224 U612 372 14) (gapC PR273 1150 1059 U273 495 345) = true := by decide +kernel
theorem g612_372 : gapC PR612 1150 1224 U612 372 14 = true := (and_t.mp ee1047).1
theorem g273_495 : gapC PR273 1150 1059 U273 495 345 = true := (and_t.mp ee1047).2
theorem ee776 : and (gapC PR215 1066 1065 U215 384 14) (gapC PR376 1150 987 U376 639 201) = true := by decide +kernel
theorem g215_384 : gapC PR215 1066 1065 U215 384 14 = true := (and_t.mp ee776).1
theorem g376_639 : gapC PR376 1150 987 U376 639 201 = true := (and_t.mp ee776).2
theorem ee1032 : and (rightsC 71 360 PR325 1150 1096 U325 111 3713 134 [([29, 29, 29], 4294967295), ([], 3623878655), ([29], 3758096383), ([27], 3758096383), ([27, 29], 3758096383)]) (gapC PR138 1150 986 U138 535 305) = true := by decide +kernel
theorem r325_0 : rightsC 71 360 PR325 1150 1096 U325 111 3713 134 [([29, 29, 29], 4294967295), ([], 3623878655), ([29], 3758096383), ([27], 3758096383), ([27, 29], 3758096383)] = true := (and_t.mp ee1032).1
theorem g138_535 : gapC PR138 1150 986 U138 535 305 = true := (and_t.mp ee1032).2
theorem g588_0 : gapC PR588 1150 1010 U588 0 486 = true := by decide +kernel
end N7

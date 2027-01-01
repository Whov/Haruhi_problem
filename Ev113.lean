import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee12 : and (gapC PR118 1150 1106 U118 0 707) (leftC 71 PR119 1150 1072 U119 1072 [] 2147483647) = true := by decide +kernel
theorem g118_0 : gapC PR118 1150 1106 U118 0 707 = true := (and_t.mp ee12).1
theorem l119_0 : leftC 71 PR119 1150 1072 U119 1072 [] 2147483647 = true := (and_t.mp ee12).2
theorem ee434 : and (gapC PR612 1150 1224 U612 270 13) (leftC 71 PR39 1150 1058 U39 1058 [] 2147483647) = true := by decide +kernel
theorem g612_270 : gapC PR612 1150 1224 U612 270 13 = true := (and_t.mp ee434).1
theorem l39_0 : leftC 71 PR39 1150 1058 U39 1058 [] 2147483647 = true := (and_t.mp ee434).2
theorem ee980 : and (smallC 136 71 360 1 true p10 [([], 4294967295)] PR10 1150 987 0 U10 190 1038 133302 2236) (rightsC 71 360 PR136 1150 1108 U136 111 3985 3728 [([], 4158652415), ([21], 3758096383), ([21, 29], 3758096383)]) = true := by decide +kernel
theorem s10 : smallC 136 71 360 1 true p10 [([], 4294967295)] PR10 1150 987 0 U10 190 1038 133302 2236 = true := (and_t.mp ee980).1
theorem r136_0 : rightsC 71 360 PR136 1150 1108 U136 111 3985 3728 [([], 4158652415), ([21], 3758096383), ([21, 29], 3758096383)] = true := (and_t.mp ee980).2
theorem ee998 : and (gapC PR207 1150 983 U207 459 381) (smallC 136 71 360 1 true p511 [([], 4294967295)] PR511 1150 866 0 U511 119 1130 131196 4221) = true := by decide +kernel
theorem g207_459 : gapC PR207 1150 983 U207 459 381 = true := (and_t.mp ee998).1
theorem s511 : smallC 136 71 360 1 true p511 [([], 4294967295)] PR511 1150 866 0 U511 119 1130 131196 4221 = true := (and_t.mp ee998).2
theorem g207_0 : gapC PR207 1150 983 U207 0 459 = true := by decide +kernel
end N7

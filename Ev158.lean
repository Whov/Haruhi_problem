import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee794 : and (rightsC 71 360 PR225 1150 1142 U225 140 1653 4022 [([29, 29], 4160749567), ([29], 3758096383)]) (smallC 136 71 360 1 true p426 [([], 4294967295)] PR426 1066 735 0 U426 164 1038 115119 1811) = true := by decide +kernel
theorem r225_0 : rightsC 71 360 PR225 1150 1142 U225 140 1653 4022 [([29, 29], 4160749567), ([29], 3758096383)] = true := (and_t.mp ee794).1
theorem s426 : smallC 136 71 360 1 true p426 [([], 4294967295)] PR426 1066 735 0 U426 164 1038 115119 1811 = true := (and_t.mp ee794).2
theorem ee903 : and (gapP PR612 1150 1224 U612 32 2 [] 2147483647) (rightsC 71 360 PR204 1150 983 U204 98 2730 4022 [([], 4294967295)]) = true := by decide +kernel
theorem g612_32_2_0 : gapP PR612 1150 1224 U612 32 2 [] 2147483647 = true := (and_t.mp ee903).1
theorem r204_0 : rightsC 71 360 PR204 1150 983 U204 98 2730 4022 [([], 4294967295)] = true := (and_t.mp ee903).2
theorem ee1091 : and (gapC PR132 1150 1104 U132 534 306) (gapC PR581 1150 1102 U581 568 272) = true := by decide +kernel
theorem g132_534 : gapC PR132 1150 1104 U132 534 306 = true := (and_t.mp ee1091).1
theorem g581_568 : gapC PR581 1150 1102 U581 568 272 = true := (and_t.mp ee1091).2
theorem ee511 : and (gapC PR599 1150 1144 U599 0 156) (leftC 71 PR213 1150 1084 U213 1084 [] 2147483647) = true := by decide +kernel
theorem g599_0 : gapC PR599 1150 1144 U599 0 156 = true := (and_t.mp ee511).1
theorem l213_0 : leftC 71 PR213 1150 1084 U213 1084 [] 2147483647 = true := (and_t.mp ee511).2
theorem g215_398 : gapC PR215 1066 1065 U215 398 16 = true := by decide +kernel
end N7

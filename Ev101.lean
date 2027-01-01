import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1124 : and (leftC 71 PR611 1150 1149 U611 1149 [] 2147483647) (and (rightsC 71 360 PR245 1150 1139 U245 111 1713 3084 [([], 4294967295)]) (gapC PR336 1150 1146 U336 740 100)) = true := by decide +kernel
theorem l611_0 : leftC 71 PR611 1150 1149 U611 1149 [] 2147483647 = true := (and_t.mp ee1124).1
theorem r245_0 : rightsC 71 360 PR245 1150 1139 U245 111 1713 3084 [([], 4294967295)] = true := (and_t.mp (and_t.mp ee1124).2).1
theorem g336_740 : gapC PR336 1150 1146 U336 740 100 = true := (and_t.mp (and_t.mp ee1124).2).2
theorem ee937 : and (smallC 136 71 360 1 true p578 [([], 4294967295)] PR578 1150 1007 0 U578 190 1878 133271 2287) (gapC PR112 1150 1129 U112 547 293) = true := by decide +kernel
theorem s578 : smallC 136 71 360 1 true p578 [([], 4294967295)] PR578 1150 1007 0 U578 190 1878 133271 2287 = true := (and_t.mp ee937).1
theorem g112_547 : gapC PR112 1150 1129 U112 547 293 = true := (and_t.mp ee937).2
theorem ee1087 : and (rightsC 71 360 PR274 1150 1115 U274 182 2706 3078 [([], 4294967295)]) (gapC PR215 1066 1065 U215 791 49) = true := by decide +kernel
theorem r274_0 : rightsC 71 360 PR274 1150 1115 U274 182 2706 3078 [([], 4294967295)] = true := (and_t.mp ee1087).1
theorem g215_791 : gapC PR215 1066 1065 U215 791 49 = true := (and_t.mp ee1087).2
theorem g481_0 : gapC PR481 1150 1073 U481 0 429 = true := by decide +kernel
theorem g442_0 : gapC PR442 1150 1103 U442 0 549 = true := by decide +kernel
theorem g560_285 : gapC PR560 1150 1149 U560 285 15 = true := by decide +kernel
end N7

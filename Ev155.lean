import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee635 : and (gapC PR215 1066 1065 U215 174 14) (leftC 71 PR524 1150 1100 U524 1100 [] 2147483647) = true := by decide +kernel
theorem g215_174 : gapC PR215 1066 1065 U215 174 14 = true := (and_t.mp ee635).1
theorem l524_0 : leftC 71 PR524 1150 1100 U524 1100 [] 2147483647 = true := (and_t.mp ee635).2
theorem ee587 : and (rightsC 71 360 PR75 1150 1149 U75 111 2549 1638 [([29, 29, 29], 4294967295), ([29], 3758096383)]) (smallC 136 71 360 1 true p351 [([], 4294967295)] PR351 1150 1048 0 U351 399 3152 95452 1047) = true := by decide +kernel
theorem r75_0 : rightsC 71 360 PR75 1150 1149 U75 111 2549 1638 [([29, 29, 29], 4294967295), ([29], 3758096383)] = true := (and_t.mp ee587).1
theorem s351 : smallC 136 71 360 1 true p351 [([], 4294967295)] PR351 1150 1048 0 U351 399 3152 95452 1047 = true := (and_t.mp ee587).2
theorem ee872 : and (gapP PR215 1066 1065 U215 152 4 [29, 29, 29, 27, 29, 29, 29] 2013265919) (gapC PR57 1150 1106 U57 661 179) = true := by decide +kernel
theorem g215_152_4_7 : gapP PR215 1066 1065 U215 152 4 [29, 29, 29, 27, 29, 29, 29] 2013265919 = true := (and_t.mp ee872).1
theorem g57_661 : gapC PR57 1150 1106 U57 661 179 = true := (and_t.mp ee872).2
theorem ee1041 : and (leftC 71 PR415 1150 1149 U415 1149 [] 2147483647) (smallC 136 71 360 1 true p429 [([], 4294967295)] PR429 1150 895 0 U429 227 1742 128181 1515) = true := by decide +kernel
theorem l415_0 : leftC 71 PR415 1150 1149 U415 1149 [] 2147483647 = true := (and_t.mp ee1041).1
theorem s429 : smallC 136 71 360 1 true p429 [([], 4294967295)] PR429 1150 895 0 U429 227 1742 128181 1515 = true := (and_t.mp ee1041).2
theorem g149_0 : gapC PR149 1150 1148 U149 0 272 = true := by decide +kernel
end N7

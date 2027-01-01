import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee245 : and (gapC PR239 1150 1123 U239 0 195) (leftC 71 PR388 1150 1124 U388 1124 [] 2147483647) = true := by decide +kernel
theorem g239_0 : gapC PR239 1150 1123 U239 0 195 = true := (and_t.mp ee245).1
theorem l388_0 : leftC 71 PR388 1150 1124 U388 1124 [] 2147483647 = true := (and_t.mp ee245).2
theorem ee430 : and (gapC PR136 1150 1108 U136 175 139) (leftC 71 PR66 1150 1068 U66 1068 [] 2147483647) = true := by decide +kernel
theorem g136_175 : gapC PR136 1150 1108 U136 175 139 = true := (and_t.mp ee430).1
theorem l66_0 : leftC 71 PR66 1150 1068 U66 1068 [] 2147483647 = true := (and_t.mp ee430).2
theorem ee581 : and (smallC 136 71 360 1 true p122 [([], 4294967295)] PR122 1150 1030 0 U122 169 1734 131783 2648) (leftC 71 PR469 1150 1038 U469 1038 [] 2147483647) = true := by decide +kernel
theorem s122 : smallC 136 71 360 1 true p122 [([], 4294967295)] PR122 1150 1030 0 U122 169 1734 131783 2648 = true := (and_t.mp ee581).1
theorem l469_0 : leftC 71 PR469 1150 1038 U469 1038 [] 2147483647 = true := (and_t.mp ee581).2
theorem ee930 : and (rightsC 71 360 PR611 1150 1149 U611 182 1049 3974 [([29], 3758096383), ([10], 4294967295)]) (gapC PR124 1150 1146 U124 730 110) = true := by decide +kernel
theorem r611_2 : rightsC 71 360 PR611 1150 1149 U611 182 1049 3974 [([29], 3758096383), ([10], 4294967295)] = true := (and_t.mp ee930).1
theorem g124_730 : gapC PR124 1150 1146 U124 730 110 = true := (and_t.mp ee930).2
theorem g612_419 : gapC PR612 1150 1224 U612 419 14 = true := by decide +kernel
end N7

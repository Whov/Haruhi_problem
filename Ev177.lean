import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee820 : and (gapP PR610 1150 1149 U610 24 3 [] 2147483647) (gapC PR362 982 944 U362 564 276) = true := by decide +kernel
theorem g610_24_3_0 : gapP PR610 1150 1149 U610 24 3 [] 2147483647 = true := (and_t.mp ee820).1
theorem g362_564 : gapC PR362 982 944 U362 564 276 = true := (and_t.mp ee820).2
theorem ee791 : and (smallC 136 71 360 1 true p31 [([], 4294967295)] PR31 1150 978 0 U31 161 1863 134085 3744) (leftC 71 PR364 1150 1147 U364 1147 [] 2147483647) = true := by decide +kernel
theorem s31 : smallC 136 71 360 1 true p31 [([], 4294967295)] PR31 1150 978 0 U31 161 1863 134085 3744 = true := (and_t.mp ee791).1
theorem l364_0 : leftC 71 PR364 1150 1147 U364 1147 [] 2147483647 = true := (and_t.mp ee791).2
theorem ee813 : and (rightsC 71 360 PR468 1150 1097 U468 111 1561 3902 [([23], 4294967295), ([27], 3758096383), ([27, 29], 3758096383)]) (rightsC 71 360 PR47 1150 957 U47 182 2742 3774 [([], 4294967295)]) = true := by decide +kernel
theorem r468_0 : rightsC 71 360 PR468 1150 1097 U468 111 1561 3902 [([23], 4294967295), ([27], 3758096383), ([27, 29], 3758096383)] = true := (and_t.mp ee813).1
theorem r47_0 : rightsC 71 360 PR47 1150 957 U47 182 2742 3774 [([], 4294967295)] = true := (and_t.mp ee813).2
theorem ee994 : and (smallC 136 71 360 1 true p111 [([], 4294967295)] PR111 1150 917 0 U111 169 1807 132341 1977) (rightsC 71 360 PR451 1150 1112 U451 140 2288 146 [([], 4294967295)]) = true := by decide +kernel
theorem s111 : smallC 136 71 360 1 true p111 [([], 4294967295)] PR111 1150 917 0 U111 169 1807 132341 1977 = true := (and_t.mp ee994).1
theorem r451_0 : rightsC 71 360 PR451 1150 1112 U451 140 2288 146 [([], 4294967295)] = true := (and_t.mp ee994).2
theorem g332_168 : gapC PR332 1150 1099 U332 168 200 = true := by decide +kernel
end N7

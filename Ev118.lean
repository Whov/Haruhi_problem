import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee50 : and (gapC PR48 1150 962 U48 0 708) (leftC 71 PR600 1150 991 U600 991 [] 2147483647) = true := by decide +kernel
theorem g48_0 : gapC PR48 1150 962 U48 0 708 = true := (and_t.mp ee50).1
theorem l600_0 : leftC 71 PR600 1150 991 U600 991 [] 2147483647 = true := (and_t.mp ee50).2
theorem ee711 : and (smallC 136 71 360 1 true p46 [([], 4294967295)] PR46 1150 1028 0 U46 190 4687 132896 2683) (gapC PR162 1150 1062 U162 700 140) = true := by decide +kernel
theorem s46 : smallC 136 71 360 1 true p46 [([], 4294967295)] PR46 1150 1028 0 U46 190 4687 132896 2683 = true := (and_t.mp ee711).1
theorem g162_700 : gapC PR162 1150 1062 U162 700 140 = true := (and_t.mp ee711).2
theorem ee742 : and (gapC PR317 1150 1026 U317 0 840) (rightsC 71 360 PR154 1150 976 U154 111 6641 3876 [([], 4160749567), ([27], 3758096383), ([27, 29], 3758096383)]) = true := by decide +kernel
theorem g317_0 : gapC PR317 1150 1026 U317 0 840 = true := (and_t.mp ee742).1
theorem r154_0 : rightsC 71 360 PR154 1150 976 U154 111 6641 3876 [([], 4160749567), ([27], 3758096383), ([27, 29], 3758096383)] = true := (and_t.mp ee742).2
theorem ee1065 : and (rightsC 71 360 PR433 1150 1065 U433 111 2354 996 [([], 4294967295)]) (rightsC 71 360 PR220 1150 1126 U220 190 1934 1490 [([], 4294967295)]) = true := by decide +kernel
theorem r433_0 : rightsC 71 360 PR433 1150 1065 U433 111 2354 996 [([], 4294967295)] = true := (and_t.mp ee1065).1
theorem r220_0 : rightsC 71 360 PR220 1150 1126 U220 190 1934 1490 [([], 4294967295)] = true := (and_t.mp ee1065).2
theorem g417_0 : gapC PR417 1150 1095 U417 0 360 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1137 : and (rightsC 71 360 PR547 1150 1008 U547 111 3303 3890 [([], 3758096383)]) (and (rightsC 71 360 PR516 1150 982 U516 182 2392 530 [([], 4294967295)]) (and (smallC 136 71 360 1 true p340 [([], 4294967295)] PR340 1150 885 0 U340 98 4965 130628 3658) (rightsC 71 360 PR184 1150 1011 U184 169 1895 390 [([], 4294967295)]))) = true := by decide +kernel
theorem r547_0 : rightsC 71 360 PR547 1150 1008 U547 111 3303 3890 [([], 3758096383)] = true := (and_t.mp ee1137).1
theorem r516_0 : rightsC 71 360 PR516 1150 982 U516 182 2392 530 [([], 4294967295)] = true := (and_t.mp (and_t.mp ee1137).2).1
theorem s340 : smallC 136 71 360 1 true p340 [([], 4294967295)] PR340 1150 885 0 U340 98 4965 130628 3658 = true := (and_t.mp (and_t.mp (and_t.mp ee1137).2).2).1
theorem r184_0 : rightsC 71 360 PR184 1150 1011 U184 169 1895 390 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp ee1137).2).2).2
theorem ee900 : and (smallC 136 71 360 1 true p195 [([], 4160749567), ([27], 3758096383), ([27, 29], 3758096383), ([27, 29, 29], 3758096383), ([27, 29, 29, 29], 4160749567), ([27, 29, 29, 29, 27], 3758096383), ([27, 29, 29, 29, 27, 29], 3758096383), ([27, 29, 29, 29, 27, 29, 29], 4160749567)] PR195 766 621 0 U195 119 1122 87938 2306) (rightsC 71 360 PR490 1150 995 U490 169 2021 3974 [([], 4294967295)]) = true := by decide +kernel
theorem s195 : smallC 136 71 360 1 true p195 [([], 4160749567), ([27], 3758096383), ([27, 29], 3758096383), ([27, 29, 29], 3758096383), ([27, 29, 29, 29], 4160749567), ([27, 29, 29, 29, 27], 3758096383), ([27, 29, 29, 29, 27, 29], 3758096383), ([27, 29, 29, 29, 27, 29, 29], 4160749567)] PR195 766 621 0 U195 119 1122 87938 2306 = true := (and_t.mp ee900).1
theorem r490_0 : rightsC 71 360 PR490 1150 995 U490 169 2021 3974 [([], 4294967295)] = true := (and_t.mp ee900).2
theorem ee741 : and (gapC PR547 1150 1008 U547 0 840) (gapC PR199 1150 1118 U199 690 150) = true := by decide +kernel
theorem g547_0 : gapC PR547 1150 1008 U547 0 840 = true := (and_t.mp ee741).1
theorem g199_690 : gapC PR199 1150 1118 U199 690 150 = true := (and_t.mp ee741).2
theorem g600_0 : gapC PR600 1150 991 U600 0 744 = true := by decide +kernel
theorem g300_0 : gapC PR300 1150 1143 U300 0 178 = true := by decide +kernel
theorem g610_264 : gapC PR610 1150 1149 U610 264 12 = true := by decide +kernel
end N7

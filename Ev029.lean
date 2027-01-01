import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee20 : and (gapC PR363 1150 1149 U363 194 57) (and (leftC 71 PR98 1150 1064 U98 1064 [] 2147483647) (and (leftC 71 PR100 1150 1108 U100 1108 [] 2147483647) (and (leftC 71 PR101 1150 1043 U101 1043 [] 2147483647) (and (leftC 71 PR102 1150 1149 U102 1149 [] 2147483647) (and (leftC 71 PR103 1150 968 U103 968 [] 2147483647) (and (leftC 71 PR552 1150 980 U552 980 [] 2147483647) (gapC PR612 1150 1224 U612 0 6))))))) = true := by decide +kernel
theorem g363_194 : gapC PR363 1150 1149 U363 194 57 = true := (and_t.mp ee20).1
theorem l98_0 : leftC 71 PR98 1150 1064 U98 1064 [] 2147483647 = true := (and_t.mp (and_t.mp ee20).2).1
theorem l100_0 : leftC 71 PR100 1150 1108 U100 1108 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp ee20).2).2).1
theorem l101_0 : leftC 71 PR101 1150 1043 U101 1043 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee20).2).2).2).1
theorem l102_0 : leftC 71 PR102 1150 1149 U102 1149 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee20).2).2).2).2).1
theorem l103_0 : leftC 71 PR103 1150 968 U103 968 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee20).2).2).2).2).2).1
theorem l552_0 : leftC 71 PR552 1150 980 U552 980 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee20).2).2).2).2).2).2).1
theorem g612_0 : gapC PR612 1150 1224 U612 0 6 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee20).2).2).2).2).2).2).2
theorem ee1009 : and (rightsC 71 360 PR428 1150 1128 U428 111 2320 4548 [([], 3758096383)]) (smallC 136 71 360 1 true p404 [([], 4294967295)] PR404 1150 897 0 U404 106 24 128648 2200) = true := by decide +kernel
theorem r428_1 : rightsC 71 360 PR428 1150 1128 U428 111 2320 4548 [([], 3758096383)] = true := (and_t.mp ee1009).1
theorem s404 : smallC 136 71 360 1 true p404 [([], 4294967295)] PR404 1150 897 0 U404 106 24 128648 2200 = true := (and_t.mp ee1009).2
theorem ee736 : and (smallC 136 71 360 1 true p110 [([], 4294967295)] PR110 1150 990 0 U110 161 66 135278 2563) (smallC 136 71 360 1 true p62 [([], 4294967295)] PR62 1150 879 0 U62 172 180 118369 4411) = true := by decide +kernel
theorem s110 : smallC 136 71 360 1 true p110 [([], 4294967295)] PR110 1150 990 0 U110 161 66 135278 2563 = true := (and_t.mp ee736).1
theorem s62 : smallC 136 71 360 1 true p62 [([], 4294967295)] PR62 1150 879 0 U62 172 180 118369 4411 = true := (and_t.mp ee736).2
theorem g148_0 : gapC PR148 1150 1068 U148 0 486 = true := by decide +kernel
theorem g468_506 : gapC PR468 1150 1097 U468 506 334 = true := by decide +kernel
end N7

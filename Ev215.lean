import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee332 : and (gapC PR610 1150 1149 U610 410 11) (leftC 71 PR387 1150 1081 U387 1081 [] 2147483647) = true := by decide +kernel
theorem g610_410 : gapC PR610 1150 1149 U610 410 11 = true := (and_t.mp ee332).1
theorem l387_0 : leftC 71 PR387 1150 1081 U387 1081 [] 2147483647 = true := (and_t.mp ee332).2
theorem ee951 : and (rightsC 71 360 PR303 1150 1149 U303 253 1765 288 [([27], 3758096383)]) (gapC PR115 1150 1067 U115 536 304) = true := by decide +kernel
theorem r303_2 : rightsC 71 360 PR303 1150 1149 U303 253 1765 288 [([27], 3758096383)] = true := (and_t.mp ee951).1
theorem g115_536 : gapC PR115 1150 1067 U115 536 304 = true := (and_t.mp ee951).2
theorem ee1073 : and (rightsC 71 360 PR87 1150 1146 U87 182 4743 3770 [([], 4227858431), ([26], 3758096383), ([26, 29], 3758096383)]) (gapC PR610 1150 1149 U610 421 11) = true := by decide +kernel
theorem r87_0 : rightsC 71 360 PR87 1150 1146 U87 182 4743 3770 [([], 4227858431), ([26], 3758096383), ([26, 29], 3758096383)] = true := (and_t.mp ee1073).1
theorem g610_421 : gapC PR610 1150 1149 U610 421 11 = true := (and_t.mp ee1073).2
theorem ee868 : and (smallC 136 71 360 1 true p566 [([], 4294967039)] PR566 1066 919 0 U566 182 4531 123660 5180) (smallC 136 71 360 1 true p43 [([], 4294967295)] PR43 1150 823 0 U43 140 1849 129839 6685) = true := by decide +kernel
theorem s566 : smallC 136 71 360 1 true p566 [([], 4294967039)] PR566 1066 919 0 U566 182 4531 123660 5180 = true := (and_t.mp ee868).1
theorem s43 : smallC 136 71 360 1 true p43 [([], 4294967295)] PR43 1150 823 0 U43 140 1849 129839 6685 = true := (and_t.mp ee868).2
theorem g570_300 : gapC PR570 1150 1149 U570 300 55 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee166 : and (gapC PR467 1150 1149 U467 350 45) (leftC 71 PR349 1150 1075 U349 1075 [] 2147483647) = true := by decide +kernel
theorem g467_350 : gapC PR467 1150 1149 U467 350 45 = true := (and_t.mp ee166).1
theorem l349_0 : leftC 71 PR349 1150 1075 U349 1075 [] 2147483647 = true := (and_t.mp ee166).2
theorem ee925 : and (rightsC 71 360 PR160 1150 1069 U160 232 2456 560 [([27], 4160749567), ([26], 3758096383), ([], 4093640703)]) (rightsC 71 360 PR444 1150 1087 U444 161 2460 900 [([], 4294967295)]) = true := by decide +kernel
theorem r160_0 : rightsC 71 360 PR160 1150 1069 U160 232 2456 560 [([27], 4160749567), ([26], 3758096383), ([], 4093640703)] = true := (and_t.mp ee925).1
theorem r444_0 : rightsC 71 360 PR444 1150 1087 U444 161 2460 900 [([], 4294967295)] = true := (and_t.mp ee925).2
theorem ee1058 : and (smallC 136 71 360 1 true p0 [([], 4294967295)] PR0 1150 986 0 U0 182 2037 135773 3214) (rightsC 71 360 PR471 1150 1041 U471 261 2123 3720 [([], 4294967295)]) = true := by decide +kernel
theorem s0 : smallC 136 71 360 1 true p0 [([], 4294967295)] PR0 1150 986 0 U0 182 2037 135773 3214 = true := (and_t.mp ee1058).1
theorem r471_0 : rightsC 71 360 PR471 1150 1041 U471 261 2123 3720 [([], 4294967295)] = true := (and_t.mp ee1058).2
theorem ee1064 : and (smallC 136 71 360 1 true p425 [([], 4227858431)] PR425 1066 926 0 U425 248 1742 119406 1979) (smallC 136 71 360 1 true p331 [([], 4294967295)] PR331 1150 878 0 U331 119 1903 132628 2801) = true := by decide +kernel
theorem s425 : smallC 136 71 360 1 true p425 [([], 4227858431)] PR425 1066 926 0 U425 248 1742 119406 1979 = true := (and_t.mp ee1064).1
theorem s331 : smallC 136 71 360 1 true p331 [([], 4294967295)] PR331 1150 878 0 U331 119 1903 132628 2801 = true := (and_t.mp ee1064).2
theorem g124_518 : gapC PR124 1150 1146 U124 518 212 = true := by decide +kernel
end N7

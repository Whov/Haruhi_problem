import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee483 : and (gapC PR164 1150 1097 U164 0 362) (leftC 71 PR285 1150 1115 U285 1115 [] 2147483647) = true := by decide +kernel
theorem g164_0 : gapC PR164 1150 1097 U164 0 362 = true := (and_t.mp ee483).1
theorem l285_0 : leftC 71 PR285 1150 1115 U285 1115 [] 2147483647 = true := (and_t.mp ee483).2
theorem ee573 : and (gapC PR321 1090 1016 U321 0 392) (gapC PR216 1150 1011 U216 785 55) = true := by decide +kernel
theorem g321_0 : gapC PR321 1090 1016 U321 0 392 = true := (and_t.mp ee573).1
theorem g216_785 : gapC PR216 1150 1011 U216 785 55 = true := (and_t.mp ee573).2
theorem ee1113 : and (rightsC 71 360 PR44 1150 1095 U44 182 2211 4154 [([], 4294967295)]) (gapC PR384 1150 1087 U384 488 352) = true := by decide +kernel
theorem r44_0 : rightsC 71 360 PR44 1150 1095 U44 182 2211 4154 [([], 4294967295)] = true := (and_t.mp ee1113).1
theorem g384_488 : gapC PR384 1150 1087 U384 488 352 = true := (and_t.mp ee1113).2
theorem ee1122 : and (rightsC 71 360 PR241 970 950 U241 140 1727 534 [([], 4294967295)]) (gapC PR209 1150 1106 U209 654 186) = true := by decide +kernel
theorem r241_0 : rightsC 71 360 PR241 970 950 U241 140 1727 534 [([], 4294967295)] = true := (and_t.mp ee1122).1
theorem g209_654 : gapC PR209 1150 1106 U209 654 186 = true := (and_t.mp ee1122).2
theorem g306_399 : gapC PR306 1150 1144 U306 399 140 = true := by decide +kernel
theorem s19 : smallC 136 71 360 1 true p19 [([], 4294967295)] PR19 1150 1016 0 U19 140 667 134440 2277 = true := by decide +kernel
end N7

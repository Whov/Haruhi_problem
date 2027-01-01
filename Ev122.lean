import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee131 : and (gapC PR599 1150 1144 U599 432 234) (leftC 71 PR386 1150 988 U386 988 [] 2147483647) = true := by decide +kernel
theorem g599_432 : gapC PR599 1150 1144 U599 432 234 = true := (and_t.mp ee131).1
theorem l386_0 : leftC 71 PR386 1150 988 U386 988 [] 2147483647 = true := (and_t.mp ee131).2
theorem ee910 : and (rightsC 71 360 PR318 1150 1129 U318 253 1816 3386 [([26], 4294967295)]) (gapC PR229 1150 1082 U229 718 122) = true := by decide +kernel
theorem r318_0 : rightsC 71 360 PR318 1150 1129 U318 253 1816 3386 [([26], 4294967295)] = true := (and_t.mp ee910).1
theorem g229_718 : gapC PR229 1150 1082 U229 718 122 = true := (and_t.mp ee910).2
theorem ee1000 : and (gapC PR239 1150 1123 U239 534 306) (rightsC 71 360 PR307 1150 1082 U307 111 5822 3206 [([], 4160749567), ([27], 3758096383), ([27, 29], 3758096383)]) = true := by decide +kernel
theorem g239_534 : gapC PR239 1150 1123 U239 534 306 = true := (and_t.mp ee1000).1
theorem r307_0 : rightsC 71 360 PR307 1150 1082 U307 111 5822 3206 [([], 4160749567), ([27], 3758096383), ([27, 29], 3758096383)] = true := (and_t.mp ee1000).2
theorem ee612 : and (gapC PR610 1150 1149 U610 182 12) (smallC 136 71 360 1 true p559 [([], 4294967295)] PR559 1150 804 0 U559 383 185 102393 762) = true := by decide +kernel
theorem g610_182 : gapC PR610 1150 1149 U610 182 12 = true := (and_t.mp ee612).1
theorem s559 : smallC 136 71 360 1 true p559 [([], 4294967295)] PR559 1150 804 0 U559 383 185 102393 762 = true := (and_t.mp ee612).2
theorem g490_0 : gapC PR490 1150 995 U490 0 479 = true := by decide +kernel
end N7

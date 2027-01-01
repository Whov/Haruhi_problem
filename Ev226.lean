import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee849 : and (rightsC 71 360 PR549 1150 1037 U549 232 3103 3674 [([], 4294967295)]) (rightsC 71 360 PR521 1150 1068 U521 111 2378 3207 [([], 4294967295)]) = true := by decide +kernel
theorem r549_0 : rightsC 71 360 PR549 1150 1037 U549 232 3103 3674 [([], 4294967295)] = true := (and_t.mp ee849).1
theorem r521_0 : rightsC 71 360 PR521 1150 1068 U521 111 2378 3207 [([], 4294967295)] = true := (and_t.mp ee849).2
theorem ee574 : and (smallC 136 71 360 1 true p341 [([], 4294967295)] PR341 1150 990 0 U341 190 1278 133299 2242) (gapC PR465 1150 1043 U465 795 45) = true := by decide +kernel
theorem s341 : smallC 136 71 360 1 true p341 [([], 4294967295)] PR341 1150 990 0 U341 190 1278 133299 2242 = true := (and_t.mp ee574).1
theorem g465_795 : gapC PR465 1150 1043 U465 795 45 = true := (and_t.mp ee574).2
theorem ee924 : and (rightsC 71 360 PR242 1150 1134 U242 111 2383 3150 [([], 4294967295)]) (smallC 136 71 360 1 true p497 [([], 4294967295)] PR497 1150 941 0 U497 219 1620 127538 5654) = true := by decide +kernel
theorem r242_0 : rightsC 71 360 PR242 1150 1134 U242 111 2383 3150 [([], 4294967295)] = true := (and_t.mp ee924).1
theorem s497 : smallC 136 71 360 1 true p497 [([], 4294967295)] PR497 1150 941 0 U497 219 1620 127538 5654 = true := (and_t.mp ee924).2
theorem ee985 : and (rightsC 71 360 PR57 1150 1106 U57 182 2496 32 [([], 4294967295)]) (smallC 136 71 360 1 true p515 [([], 4294967295)] PR515 1150 916 0 U515 211 4690 131359 5258) = true := by decide +kernel
theorem r57_0 : rightsC 71 360 PR57 1150 1106 U57 182 2496 32 [([], 4294967295)] = true := (and_t.mp ee985).1
theorem s515 : smallC 136 71 360 1 true p515 [([], 4294967295)] PR515 1150 916 0 U515 211 4690 131359 5258 = true := (and_t.mp ee985).2
theorem g115_0 : gapC PR115 1150 1067 U115 0 536 = true := by decide +kernel
end N7

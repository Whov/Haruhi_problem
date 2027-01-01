import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee507 : and (rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([25, 29, 29, 29, 27, 29, 29], 4160749567), ([26, 29, 29, 27, 29, 29], 3758096383)]) (leftC 71 PR218 1150 1137 U218 1137 [] 2147483647) = true := by decide +kernel
theorem r135_9 : rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([25, 29, 29, 29, 27, 29, 29], 4160749567), ([26, 29, 29, 27, 29, 29], 3758096383)] = true := (and_t.mp ee507).1
theorem l218_0 : leftC 71 PR218 1150 1137 U218 1137 [] 2147483647 = true := (and_t.mp ee507).2
theorem ee897 : and (gapC PR516 1150 982 U516 433 407) (gapC PR611 1150 1149 U611 785 55) = true := by decide +kernel
theorem g516_433 : gapC PR516 1150 982 U516 433 407 = true := (and_t.mp ee897).1
theorem g611_785 : gapC PR611 1150 1149 U611 785 55 = true := (and_t.mp ee897).2
theorem ee767 : and (gapC PR303 1150 1149 U303 84 60) (gapC PR379 1150 1077 U379 649 191) = true := by decide +kernel
theorem g303_84 : gapC PR303 1150 1149 U303 84 60 = true := (and_t.mp ee767).1
theorem g379_649 : gapC PR379 1150 1077 U379 649 191 = true := (and_t.mp ee767).2
theorem ee830 : and (gapC PR612 1150 1224 U612 192 6) (smallC 136 71 360 1 true p58 [([], 4294967295)] PR58 1150 943 0 U58 206 3182 125454 3140) = true := by decide +kernel
theorem g612_192 : gapC PR612 1150 1224 U612 192 6 = true := (and_t.mp ee830).1
theorem s58 : smallC 136 71 360 1 true p58 [([], 4294967295)] PR58 1150 943 0 U58 206 3182 125454 3140 = true := (and_t.mp ee830).2
theorem g309_0 : gapC PR309 1150 1071 U309 0 492 = true := by decide +kernel
end N7

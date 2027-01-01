import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee822 : and (smallC 136 71 360 1 true p374 [([], 4294967295)] PR374 1150 932 0 U374 140 1764 133672 2961) (gapC PR474 1150 1105 U474 566 274) = true := by decide +kernel
theorem s374 : smallC 136 71 360 1 true p374 [([], 4294967295)] PR374 1150 932 0 U374 140 1764 133672 2961 = true := (and_t.mp ee822).1
theorem g474_566 : gapC PR474 1150 1105 U474 566 274 = true := (and_t.mp ee822).2
theorem ee493 : and (rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([26, 29, 29, 29], 4294967295), ([26, 29, 29, 27], 3758096383), ([25, 29, 29, 29, 27], 3758096383), ([], 4060086271), ([25, 29, 29, 29, 27, 29], 3758096383), ([26, 29, 29, 27, 29], 3758096383), ([25, 29], 3758096383)]) (leftC 71 PR229 1150 1082 U229 1082 [] 2147483647) = true := by decide +kernel
theorem r135_0 : rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([26, 29, 29, 29], 4294967295), ([26, 29, 29, 27], 3758096383), ([25, 29, 29, 29, 27], 3758096383), ([], 4060086271), ([25, 29, 29, 29, 27, 29], 3758096383), ([26, 29, 29, 27, 29], 3758096383), ([25, 29], 3758096383)] = true := (and_t.mp ee493).1
theorem l229_0 : leftC 71 PR229 1150 1082 U229 1082 [] 2147483647 = true := (and_t.mp ee493).2
theorem ee728 : and (gapC PR612 1150 1224 U612 516 14) (smallC 136 71 360 1 true p495 [([], 4294967295)] PR495 1150 830 0 U495 243 4495 119752 2979) = true := by decide +kernel
theorem g612_516 : gapC PR612 1150 1224 U612 516 14 = true := (and_t.mp ee728).1
theorem s495 : smallC 136 71 360 1 true p495 [([], 4294967295)] PR495 1150 830 0 U495 243 4495 119752 2979 = true := (and_t.mp ee728).2
theorem ee845 : and (gapC PR612 1150 1224 U612 542 10) (smallC 136 71 360 1 true p104 [([], 3758096383)] PR104 892 669 0 U104 111 1615 100753 6957) = true := by decide +kernel
theorem g612_542 : gapC PR612 1150 1224 U612 542 10 = true := (and_t.mp ee845).1
theorem s104 : smallC 136 71 360 1 true p104 [([], 3758096383)] PR104 892 669 0 U104 111 1615 100753 6957 = true := (and_t.mp ee845).2
theorem g61_488 : gapC PR61 1150 1148 U61 488 60 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee46 : and (gapC PR125 1150 1084 U125 0 271) (and (headC 136 71 1 true p421 PR421 1150 1046 0 U421 111 134 136941 2106) (and (headC 136 71 1 true p422 PR422 1150 971 0 U422 111 3036 136627 2345) (and (headC 136 71 1 true p428 PR428 1150 1128 0 U428 111 4548 136809 2320) (and (headC 136 71 1 true p430 PR430 1150 979 0 U430 111 996 136879 2101) (and (headC 136 71 1 true p431 PR431 1150 1070 0 U431 211 2664 134897 1874) (and (headC 136 71 1 true p433 PR433 1150 1065 0 U433 111 996 136712 2354) (and (headC 136 71 1 true p435 PR435 1150 1083 0 U435 111 726 136386 2698) (and (headC 136 71 1 true p436 PR436 1150 1149 0 U436 232 1130 136176 1824) (and (headC 136 71 1 true p438 PR438 1090 993 0 U438 190 4154 126686 1838) (and (headC 136 71 1 true p442 PR442 1150 1103 0 U442 119 1830 133982 1672) (headC 136 71 1 true p444 PR444 1150 1087 0 U444 161 900 135478 2460))))))))))) = true := by decide +kernel
theorem g125_0 : gapC PR125 1150 1084 U125 0 271 = true := (and_t.mp ee46).1
theorem h421 : headC 136 71 1 true p421 PR421 1150 1046 0 U421 111 134 136941 2106 = true := (and_t.mp (and_t.mp ee46).2).1
theorem h422 : headC 136 71 1 true p422 PR422 1150 971 0 U422 111 3036 136627 2345 = true := (and_t.mp (and_t.mp (and_t.mp ee46).2).2).1
theorem h428 : headC 136 71 1 true p428 PR428 1150 1128 0 U428 111 4548 136809 2320 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee46).2).2).2).1
theorem h430 : headC 136 71 1 true p430 PR430 1150 979 0 U430 111 996 136879 2101 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee46).2).2).2).2).1
theorem h431 : headC 136 71 1 true p431 PR431 1150 1070 0 U431 211 2664 134897 1874 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee46).2).2).2).2).2).1
theorem h433 : headC 136 71 1 true p433 PR433 1150 1065 0 U433 111 996 136712 2354 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee46).2).2).2).2).2).2).1
theorem h435 : headC 136 71 1 true p435 PR435 1150 1083 0 U435 111 726 136386 2698 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee46).2).2).2).2).2).2).2).1
theorem h436 : headC 136 71 1 true p436 PR436 1150 1149 0 U436 232 1130 136176 1824 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee46).2).2).2).2).2).2).2).2).1
theorem h438 : headC 136 71 1 true p438 PR438 1090 993 0 U438 190 4154 126686 1838 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee46).2).2).2).2).2).2).2).2).2).1
theorem h442 : headC 136 71 1 true p442 PR442 1150 1103 0 U442 119 1830 133982 1672 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee46).2).2).2).2).2).2).2).2).2).2).1
theorem h444 : headC 136 71 1 true p444 PR444 1150 1087 0 U444 161 900 135478 2460 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee46).2).2).2).2).2).2).2).2).2).2).2
theorem ee825 : and (gapC PR612 1150 1224 U612 86 42) (smallC 136 71 360 1 true p498 [([], 4294967295)] PR498 1150 770 0 U498 219 4482 128447 4574) = true := by decide +kernel
theorem g612_86 : gapC PR612 1150 1224 U612 86 42 = true := (and_t.mp ee825).1
theorem s498 : smallC 136 71 360 1 true p498 [([], 4294967295)] PR498 1150 770 0 U498 219 4482 128447 4574 = true := (and_t.mp ee825).2
theorem ee603 : and (gapC PR394 1150 1007 U394 0 840) (leftC 71 PR321 1090 1016 U321 1016 [] 2147483647) = true := by decide +kernel
theorem g394_0 : gapC PR394 1150 1007 U394 0 840 = true := (and_t.mp ee603).1
theorem l321_0 : leftC 71 PR321 1090 1016 U321 1016 [] 2147483647 = true := (and_t.mp ee603).2
theorem g319_264 : gapC PR319 1150 1081 U319 264 193 = true := by decide +kernel
theorem r395_0 : rightsC 71 360 PR395 1090 1019 U395 111 3495 1718 [([], 4160749567), ([27], 3758096383), ([27, 29], 3758096383)] = true := by decide +kernel
end N7

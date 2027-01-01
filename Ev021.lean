import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee47 : and (gapC PR167 1150 1037 U167 0 574) (and (headC 136 71 1 true p447 PR447 1150 1054 0 U447 169 367 132582 1873) (and (headC 136 71 1 true p448 PR448 1150 1022 0 U448 119 1842 134046 1527) (and (headC 136 71 1 true p450 PR450 1150 1123 0 U450 182 3174 136447 2677) (and (headC 136 71 1 true p451 PR451 1150 1112 0 U451 140 146 134525 2288) (and (headC 136 71 1 true p452 PR452 1150 1149 0 U452 111 174 137443 1707) (and (headC 136 71 1 true p454 PR454 1150 1059 0 U454 140 4158 134655 2105) (and (headC 136 71 1 true p455 PR455 1150 1106 0 U455 211 3986 134273 2534) (and (headC 136 71 1 true p456 PR456 1150 1043 0 U456 161 900 135531 2363) (and (headC 136 71 1 true p457 PR457 1150 1068 0 U457 111 3636 136357 2712) (and (headC 136 71 1 true p458 PR458 1150 1042 0 U458 169 3974 132461 1982) (headC 136 71 1 true p460 PR460 1066 1026 0 U460 219 3678 119540 4077))))))))))) = true := by decide +kernel
theorem g167_0 : gapC PR167 1150 1037 U167 0 574 = true := (and_t.mp ee47).1
theorem h447 : headC 136 71 1 true p447 PR447 1150 1054 0 U447 169 367 132582 1873 = true := (and_t.mp (and_t.mp ee47).2).1
theorem h448 : headC 136 71 1 true p448 PR448 1150 1022 0 U448 119 1842 134046 1527 = true := (and_t.mp (and_t.mp (and_t.mp ee47).2).2).1
theorem h450 : headC 136 71 1 true p450 PR450 1150 1123 0 U450 182 3174 136447 2677 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee47).2).2).2).1
theorem h451 : headC 136 71 1 true p451 PR451 1150 1112 0 U451 140 146 134525 2288 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee47).2).2).2).2).1
theorem h452 : headC 136 71 1 true p452 PR452 1150 1149 0 U452 111 174 137443 1707 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee47).2).2).2).2).2).1
theorem h454 : headC 136 71 1 true p454 PR454 1150 1059 0 U454 140 4158 134655 2105 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee47).2).2).2).2).2).2).1
theorem h455 : headC 136 71 1 true p455 PR455 1150 1106 0 U455 211 3986 134273 2534 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee47).2).2).2).2).2).2).2).1
theorem h456 : headC 136 71 1 true p456 PR456 1150 1043 0 U456 161 900 135531 2363 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee47).2).2).2).2).2).2).2).2).1
theorem h457 : headC 136 71 1 true p457 PR457 1150 1068 0 U457 111 3636 136357 2712 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee47).2).2).2).2).2).2).2).2).2).1
theorem h458 : headC 136 71 1 true p458 PR458 1150 1042 0 U458 169 3974 132461 1982 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee47).2).2).2).2).2).2).2).2).2).2).1
theorem h460 : headC 136 71 1 true p460 PR460 1066 1026 0 U460 219 3678 119540 4077 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee47).2).2).2).2).2).2).2).2).2).2).2
theorem ee839 : and (smallC 136 71 360 1 true p479 [([], 4294967295)] PR479 1150 1004 0 U479 140 408 134496 2209) (rightsC 71 360 PR82 1150 1148 U82 140 2011 1584 [([], 4294967295)]) = true := by decide +kernel
theorem s479 : smallC 136 71 360 1 true p479 [([], 4294967295)] PR479 1150 1004 0 U479 140 408 134496 2209 = true := (and_t.mp ee839).1
theorem r82_0 : rightsC 71 360 PR82 1150 1148 U82 140 2011 1584 [([], 4294967295)] = true := (and_t.mp ee839).2
theorem ee803 : and (gapC PR612 1150 1224 U612 79 7) (gapC PR442 1150 1103 U442 549 291) = true := by decide +kernel
theorem g612_79 : gapC PR612 1150 1224 U612 79 7 = true := (and_t.mp ee803).1
theorem g442_549 : gapC PR442 1150 1103 U442 549 291 = true := (and_t.mp ee803).2
theorem s150 : smallC 136 71 360 1 true p150 [([], 4294967295)] PR150 1150 1102 0 U150 140 4154 133793 3010 = true := by decide +kernel
theorem g416_144 : gapC PR416 1150 1149 U416 144 50 = true := by decide +kernel
end N7

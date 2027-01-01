import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1 : and (gapC PR323 1150 1052 U323 0 566) (leftC 71 PR363 1150 1149 U363 1149 [] 2147483647) = true := by decide +kernel
theorem g323_0 : gapC PR323 1150 1052 U323 0 566 = true := (and_t.mp ee1).1
theorem l363_0 : leftC 71 PR363 1150 1149 U363 1149 [] 2147483647 = true := (and_t.mp ee1).2
theorem ee1106 : and (rightsC 71 360 PR336 1150 1146 U336 182 4758 3770 [([], 4227858431), ([26], 3758096383), ([26, 29], 3758096383)]) (smallC 136 71 360 1 true p70 [([], 4294967295)] PR70 1150 912 0 U70 106 2526 128616 2247) = true := by decide +kernel
theorem r336_0 : rightsC 71 360 PR336 1150 1146 U336 182 4758 3770 [([], 4227858431), ([26], 3758096383), ([26, 29], 3758096383)] = true := (and_t.mp ee1106).1
theorem s70 : smallC 136 71 360 1 true p70 [([], 4294967295)] PR70 1150 912 0 U70 106 2526 128616 2247 = true := (and_t.mp ee1106).2
theorem ee576 : and (gapC PR560 1150 1149 U560 180 20) (leftC 71 PR327 1150 1060 U327 1060 [] 2147483647) = true := by decide +kernel
theorem g560_180 : gapC PR560 1150 1149 U560 180 20 = true := (and_t.mp ee576).1
theorem l327_0 : leftC 71 PR327 1150 1060 U327 1060 [] 2147483647 = true := (and_t.mp ee576).2
theorem ee851 : and (gapC PR363 1150 1149 U363 368 28) (gapC PR97 1150 1149 U97 675 165) = true := by decide +kernel
theorem g363_368 : gapC PR363 1150 1149 U363 368 28 = true := (and_t.mp ee851).1
theorem g97_675 : gapC PR97 1150 1149 U97 675 165 = true := (and_t.mp ee851).2
theorem g199_0 : gapC PR199 1150 1118 U199 0 371 = true := by decide +kernel
end N7

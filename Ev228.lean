import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1038 : and (rightsC 71 360 PR256 1150 1085 U256 232 2095 1874 [([], 4294967295)]) (smallC 136 71 360 1 true p358 [([], 4294967295)] PR358 1150 875 0 U358 211 1283 133310 3266) = true := by decide +kernel
theorem r256_0 : rightsC 71 360 PR256 1150 1085 U256 232 2095 1874 [([], 4294967295)] = true := (and_t.mp ee1038).1
theorem s358 : smallC 136 71 360 1 true p358 [([], 4294967295)] PR358 1150 875 0 U358 211 1283 133310 3266 = true := (and_t.mp ee1038).2
theorem ee1004 : and (rightsC 71 360 PR283 1150 1147 U283 232 1720 168 [([], 4294967295)]) (rightsC 71 360 PR219 1150 1069 U219 40 4771 1638 [([], 3758096383), ([29, 29], 3758096383), ([29], 3758096383)]) = true := by decide +kernel
theorem r283_0 : rightsC 71 360 PR283 1150 1147 U283 232 1720 168 [([], 4294967295)] = true := (and_t.mp ee1004).1
theorem r219_0 : rightsC 71 360 PR219 1150 1069 U219 40 4771 1638 [([], 3758096383), ([29, 29], 3758096383), ([29], 3758096383)] = true := (and_t.mp ee1004).2
theorem ee480 : and (gapC PR468 1150 1097 U468 122 142) (smallC 136 71 360 1 true p23 [([], 4294967295)] PR23 1150 872 0 U23 368 3632 78219 854) = true := by decide +kernel
theorem g468_122 : gapC PR468 1150 1097 U468 122 142 = true := (and_t.mp ee480).1
theorem s23 : smallC 136 71 360 1 true p23 [([], 4294967295)] PR23 1150 872 0 U23 368 3632 78219 854 = true := (and_t.mp ee480).2
theorem ee1075 : and (smallC 136 71 360 1 true p598 [([], 4294967295)] PR598 1150 986 0 U598 140 420 131650 5037) (smallC 136 71 360 1 true p255 [([], 4294967295)] PR255 1150 910 0 U255 169 444 131276 3035) = true := by decide +kernel
theorem s598 : smallC 136 71 360 1 true p598 [([], 4294967295)] PR598 1150 986 0 U598 140 420 131650 5037 = true := (and_t.mp ee1075).1
theorem s255 : smallC 136 71 360 1 true p255 [([], 4294967295)] PR255 1150 910 0 U255 169 444 131276 3035 = true := (and_t.mp ee1075).2
theorem g373_510 : gapC PR373 1150 1149 U373 510 164 = true := by decide +kernel
end N7

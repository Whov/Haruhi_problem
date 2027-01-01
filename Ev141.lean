import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee721 : and (rightsC 71 360 PR222 1150 1122 U222 161 1663 1470 [([], 4294967295)]) (smallC 136 71 360 1 true p296 [([], 4294967295)] PR296 1066 832 0 U296 159 3624 106654 2911) = true := by decide +kernel
theorem r222_0 : rightsC 71 360 PR222 1150 1122 U222 161 1663 1470 [([], 4294967295)] = true := (and_t.mp ee721).1
theorem s296 : smallC 136 71 360 1 true p296 [([], 4294967295)] PR296 1066 832 0 U296 159 3624 106654 2911 = true := (and_t.mp ee721).2
theorem ee1084 : and (rightsC 71 360 PR78 1150 1147 U78 182 5017 3770 [([27, 29, 29, 29], 4294967295), ([27], 3758096383), ([26], 3758096383), ([27, 29], 3758096383), ([], 4093640703), ([26, 29], 3758096383)]) (gapC PR180 1150 1038 U180 516 324) = true := by decide +kernel
theorem r78_0 : rightsC 71 360 PR78 1150 1147 U78 182 5017 3770 [([27, 29, 29, 29], 4294967295), ([27], 3758096383), ([26], 3758096383), ([27, 29], 3758096383), ([], 4093640703), ([26, 29], 3758096383)] = true := (and_t.mp ee1084).1
theorem g180_516 : gapC PR180 1150 1038 U180 516 324 = true := (and_t.mp ee1084).2
theorem ee888 : and (gapC PR106 982 898 U106 0 840) (rightsC 71 360 PR456 1150 1043 U456 161 2363 900 [([], 4294967295)]) = true := by decide +kernel
theorem g106_0 : gapC PR106 982 898 U106 0 840 = true := (and_t.mp ee888).1
theorem r456_0 : rightsC 71 360 PR456 1150 1043 U456 161 2363 900 [([], 4294967295)] = true := (and_t.mp ee888).2
theorem ee1023 : and (gapC PR215 1066 1065 U215 62 16) (gapC PR551 1150 1016 U551 710 130) = true := by decide +kernel
theorem g215_62 : gapC PR215 1066 1065 U215 62 16 = true := (and_t.mp ee1023).1
theorem g551_710 : gapC PR551 1150 1016 U551 710 130 = true := (and_t.mp ee1023).2
theorem g311_0 : gapC PR311 1150 1114 U311 0 422 = true := by decide +kernel
end N7

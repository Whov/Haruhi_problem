import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee30 : and (gapC PR24 1150 1042 U24 0 815) (and (headC 136 71 1 true p147 PR147 1150 1042 0 U147 182 3052 136405 2638) (and (headC 136 71 1 true p148 PR148 1150 1068 0 U148 98 1056 132246 2223) (and (headC 136 71 1 true p149 PR149 1150 1148 0 U149 111 1614 136846 2303) (and (headC 136 71 1 true p152 PR152 1150 1039 0 U152 161 3768 135492 2398) (and (headC 136 71 1 true p153 PR153 1150 1057 0 U153 161 60 135573 2335) (and (headC 136 71 1 true p154 PR154 1150 976 60 U154 111 3876 132396 6641) (and (headC 136 71 1 true p156 PR156 1150 1005 0 U156 182 3052 136087 2919) (and (headC 136 71 1 true p159 PR159 1150 1105 0 U159 182 84 136154 2952) (and (headC 136 71 1 true p160 PR160 1150 1069 0 U160 232 560 135464 2456) (and (headC 136 71 1 true p162 PR162 1150 1062 0 U162 119 2654 133459 2154) (headC 136 71 1 true p163 PR163 1150 1057 0 U163 111 3276 136495 2563))))))))))) = true := by decide +kernel
theorem g24_0 : gapC PR24 1150 1042 U24 0 815 = true := (and_t.mp ee30).1
theorem h147 : headC 136 71 1 true p147 PR147 1150 1042 0 U147 182 3052 136405 2638 = true := (and_t.mp (and_t.mp ee30).2).1
theorem h148 : headC 136 71 1 true p148 PR148 1150 1068 0 U148 98 1056 132246 2223 = true := (and_t.mp (and_t.mp (and_t.mp ee30).2).2).1
theorem h149 : headC 136 71 1 true p149 PR149 1150 1148 0 U149 111 1614 136846 2303 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee30).2).2).2).1
theorem h152 : headC 136 71 1 true p152 PR152 1150 1039 0 U152 161 3768 135492 2398 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee30).2).2).2).2).1
theorem h153 : headC 136 71 1 true p153 PR153 1150 1057 0 U153 161 60 135573 2335 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee30).2).2).2).2).2).1
theorem h154 : headC 136 71 1 true p154 PR154 1150 976 60 U154 111 3876 132396 6641 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee30).2).2).2).2).2).2).1
theorem h156 : headC 136 71 1 true p156 PR156 1150 1005 0 U156 182 3052 136087 2919 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee30).2).2).2).2).2).2).2).1
theorem h159 : headC 136 71 1 true p159 PR159 1150 1105 0 U159 182 84 136154 2952 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee30).2).2).2).2).2).2).2).2).1
theorem h160 : headC 136 71 1 true p160 PR160 1150 1069 0 U160 232 560 135464 2456 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee30).2).2).2).2).2).2).2).2).2).1
theorem h162 : headC 136 71 1 true p162 PR162 1150 1062 0 U162 119 2654 133459 2154 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee30).2).2).2).2).2).2).2).2).2).2).1
theorem h163 : headC 136 71 1 true p163 PR163 1150 1057 0 U163 111 3276 136495 2563 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee30).2).2).2).2).2).2).2).2).2).2).2
theorem ee940 : and (gapP PR215 1066 1065 U215 152 4 [29, 29, 29, 27, 29, 29] 1610612735) (rightsC 71 360 PR228 1150 1025 U228 111 2568 2966 [([], 4294967295)]) = true := by decide +kernel
theorem g215_152_4_6 : gapP PR215 1066 1065 U215 152 4 [29, 29, 29, 27, 29, 29] 1610612735 = true := (and_t.mp ee940).1
theorem r228_0 : rightsC 71 360 PR228 1150 1025 U228 111 2568 2966 [([], 4294967295)] = true := (and_t.mp ee940).2
theorem ee672 : and (smallC 136 71 360 1 true p27 [([], 4294967295)] PR27 1150 998 0 U27 140 1862 134755 1944) (leftC 71 PR309 1150 1071 U309 1071 [] 2147483647) = true := by decide +kernel
theorem s27 : smallC 136 71 360 1 true p27 [([], 4294967295)] PR27 1150 998 0 U27 140 1862 134755 1944 = true := (and_t.mp ee672).1
theorem l309_0 : leftC 71 PR309 1150 1071 U309 1071 [] 2147483647 = true := (and_t.mp ee672).2
theorem g28_252 : gapC PR28 1150 1149 U28 252 178 = true := by decide +kernel
theorem g611_152 : gapC PR611 1150 1149 U611 152 18 = true := by decide +kernel
end N7

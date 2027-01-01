import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee29 : and (gapC PR163 1150 1057 U163 0 430) (and (headC 136 71 1 true p124 PR124 1150 1146 0 U124 232 294 135929 2068) (and (headC 136 71 1 true p125 PR125 1150 1084 0 U125 190 1016 133785 1850) (and (headC 136 71 1 true p128 PR128 1066 1015 0 U128 198 4106 119595 2945) (and (headC 136 71 1 true p132 PR132 1150 1104 0 U132 111 3084 136538 2567) (and (headC 136 71 1 true p135 PR135 1150 1149 0 U135 253 296 137147 2003) (and (headC 136 71 1 true p136 PR136 1150 1108 0 U136 111 3728 135124 3985) (and (headC 136 71 1 true p138 PR138 1150 986 0 U138 119 1470 133305 2232) (and (headC 136 71 1 true p139 PR139 1150 965 0 U139 190 1742 132822 2694) (and (headC 136 71 1 true p140 PR140 1066 1063 0 U140 135 3650 116149 3241) (and (headC 136 71 1 true p145 PR145 1150 1066 0 U145 182 3048 136288 2779) (headC 136 71 1 true p146 PR146 1150 1064 18 U146 190 1694 133194 2439))))))))))) = true := by decide +kernel
theorem g163_0 : gapC PR163 1150 1057 U163 0 430 = true := (and_t.mp ee29).1
theorem h124 : headC 136 71 1 true p124 PR124 1150 1146 0 U124 232 294 135929 2068 = true := (and_t.mp (and_t.mp ee29).2).1
theorem h125 : headC 136 71 1 true p125 PR125 1150 1084 0 U125 190 1016 133785 1850 = true := (and_t.mp (and_t.mp (and_t.mp ee29).2).2).1
theorem h128 : headC 136 71 1 true p128 PR128 1066 1015 0 U128 198 4106 119595 2945 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee29).2).2).2).1
theorem h132 : headC 136 71 1 true p132 PR132 1150 1104 0 U132 111 3084 136538 2567 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee29).2).2).2).2).1
theorem h135 : headC 136 71 1 true p135 PR135 1150 1149 0 U135 253 296 137147 2003 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee29).2).2).2).2).2).1
theorem h136 : headC 136 71 1 true p136 PR136 1150 1108 0 U136 111 3728 135124 3985 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee29).2).2).2).2).2).2).1
theorem h138 : headC 136 71 1 true p138 PR138 1150 986 0 U138 119 1470 133305 2232 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee29).2).2).2).2).2).2).2).1
theorem h139 : headC 136 71 1 true p139 PR139 1150 965 0 U139 190 1742 132822 2694 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee29).2).2).2).2).2).2).2).2).1
theorem h140 : headC 136 71 1 true p140 PR140 1066 1063 0 U140 135 3650 116149 3241 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee29).2).2).2).2).2).2).2).2).2).1
theorem h145 : headC 136 71 1 true p145 PR145 1150 1066 0 U145 182 3048 136288 2779 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee29).2).2).2).2).2).2).2).2).2).2).1
theorem h146 : headC 136 71 1 true p146 PR146 1150 1064 18 U146 190 1694 133194 2439 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee29).2).2).2).2).2).2).2).2).2).2).2
theorem ee841 : and (smallC 136 71 360 1 true p528 [([], 4160749567)] PR528 1150 1037 0 U528 261 4348 130785 4803) (smallC 136 71 360 1 true p99 [([], 4294967295)] PR99 1150 946 0 U99 164 3174 124325 1972) = true := by decide +kernel
theorem s528 : smallC 136 71 360 1 true p528 [([], 4160749567)] PR528 1150 1037 0 U528 261 4348 130785 4803 = true := (and_t.mp ee841).1
theorem s99 : smallC 136 71 360 1 true p99 [([], 4294967295)] PR99 1150 946 0 U99 164 3174 124325 1972 = true := (and_t.mp ee841).2
theorem ee1006 : and (smallC 136 71 360 1 true p400 [([], 4294967295)] PR400 1150 932 0 U400 119 1032 133179 2304) (rightsC 71 360 PR34 1150 1147 U34 161 1614 3254 [([], 4294967295)]) = true := by decide +kernel
theorem s400 : smallC 136 71 360 1 true p400 [([], 4294967295)] PR400 1150 932 0 U400 119 1032 133179 2304 = true := (and_t.mp ee1006).1
theorem r34_0 : rightsC 71 360 PR34 1150 1147 U34 161 1614 3254 [([], 4294967295)] = true := (and_t.mp ee1006).2
theorem g149_272 : gapC PR149 1150 1148 U149 272 261 = true := by decide +kernel
theorem r135_4 : rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([27, 27], 4294967295), ([27, 29, 29, 29, 26], 3758096383)] = true := by decide +kernel
end N7

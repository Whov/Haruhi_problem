import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee40 : and (gapC PR275 1150 1071 U275 0 395) (and (headC 136 71 1 true p306 PR306 1150 1144 0 U306 161 1262 135827 2168) (and (headC 136 71 1 true p307 PR307 1150 1082 0 U307 111 3206 133261 5822) (and (headC 136 71 1 true p308 PR308 1150 1004 0 U308 119 528 132849 2706) (and (headC 136 71 1 true p309 PR309 1150 1071 0 U309 182 3174 134860 4212) (and (headC 136 71 1 true p310 PR310 1150 1126 0 U310 161 900 135905 2072) (and (headC 136 71 1 true p311 PR311 1150 1114 0 U311 111 3636 136411 2704) (and (headC 136 71 1 true p313 PR313 1150 1149 32 U313 182 924 136921 2261) (and (headC 136 71 1 true p314 PR314 1150 1068 0 U314 111 3302 136329 2740) (and (headC 136 71 1 true p316 PR316 1150 1001 0 U316 190 486 133477 2075) (and (headC 136 71 1 true p317 PR317 1150 1026 12 U317 98 1974 132431 2008) (headC 136 71 1 true p318 PR318 1150 1129 0 U318 253 3386 137314 1816))))))))))) = true := by decide +kernel
theorem g275_0 : gapC PR275 1150 1071 U275 0 395 = true := (and_t.mp ee40).1
theorem h306 : headC 136 71 1 true p306 PR306 1150 1144 0 U306 161 1262 135827 2168 = true := (and_t.mp (and_t.mp ee40).2).1
theorem h307 : headC 136 71 1 true p307 PR307 1150 1082 0 U307 111 3206 133261 5822 = true := (and_t.mp (and_t.mp (and_t.mp ee40).2).2).1
theorem h308 : headC 136 71 1 true p308 PR308 1150 1004 0 U308 119 528 132849 2706 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee40).2).2).2).1
theorem h309 : headC 136 71 1 true p309 PR309 1150 1071 0 U309 182 3174 134860 4212 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee40).2).2).2).2).1
theorem h310 : headC 136 71 1 true p310 PR310 1150 1126 0 U310 161 900 135905 2072 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee40).2).2).2).2).2).1
theorem h311 : headC 136 71 1 true p311 PR311 1150 1114 0 U311 111 3636 136411 2704 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee40).2).2).2).2).2).2).1
theorem h313 : headC 136 71 1 true p313 PR313 1150 1149 32 U313 182 924 136921 2261 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee40).2).2).2).2).2).2).2).1
theorem h314 : headC 136 71 1 true p314 PR314 1150 1068 0 U314 111 3302 136329 2740 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee40).2).2).2).2).2).2).2).2).1
theorem h316 : headC 136 71 1 true p316 PR316 1150 1001 0 U316 190 486 133477 2075 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee40).2).2).2).2).2).2).2).2).2).1
theorem h317 : headC 136 71 1 true p317 PR317 1150 1026 12 U317 98 1974 132431 2008 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee40).2).2).2).2).2).2).2).2).2).2).1
theorem h318 : headC 136 71 1 true p318 PR318 1150 1129 0 U318 253 3386 137314 1816 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee40).2).2).2).2).2).2).2).2).2).2).2
theorem ee1033 : and (smallC 136 71 360 1 true p347 [([], 4294967295)] PR347 1150 956 0 U347 140 806 134409 2248) (rightsC 71 360 PR69 1090 986 U69 182 2366 32 [([], 4294967295)]) = true := by decide +kernel
theorem s347 : smallC 136 71 360 1 true p347 [([], 4294967295)] PR347 1150 956 0 U347 140 806 134409 2248 = true := (and_t.mp ee1033).1
theorem r69_0 : rightsC 71 360 PR69 1090 986 U69 182 2366 32 [([], 4294967295)] = true := (and_t.mp ee1033).2
theorem ee926 : and (smallC 136 71 360 1 true p190 [([], 4294967295)] PR190 982 891 0 U190 198 1561 110973 1867) (smallC 136 71 360 1 true p486 [([], 4294967295)] PR486 1150 967 0 U486 177 1488 127807 3111) = true := by decide +kernel
theorem s190 : smallC 136 71 360 1 true p190 [([], 4294967295)] PR190 982 891 0 U190 198 1561 110973 1867 = true := (and_t.mp ee926).1
theorem s486 : smallC 136 71 360 1 true p486 [([], 4294967295)] PR486 1150 967 0 U486 177 1488 127807 3111 = true := (and_t.mp ee926).2
theorem g230_384 : gapC PR230 1150 1085 U230 384 449 = true := by decide +kernel
theorem g363_290 : gapC PR363 1150 1149 U363 290 22 = true := by decide +kernel
end N7

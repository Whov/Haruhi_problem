import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee24 : and (gapC PR560 1150 1149 U560 0 30) (and (rightsC 71 360 PR363 1150 1149 U363 374 1149 2 [([], 4294967295)]) (and (headC 136 71 1 true p9 PR9 1150 998 0 U9 161 421 134744 3105) (and (headC 136 71 1 true p11 PR11 1150 1111 0 U11 182 420 137366 1746) (and (headC 136 71 1 true p14 PR14 1150 1076 0 U14 111 3924 137005 2072) (and (headC 136 71 1 true p15 PR15 1150 1034 0 U15 161 420 135443 2442) (and (headC 136 71 1 true p18 PR18 1150 989 0 U18 140 156 134630 2060) (and (headC 136 71 1 true p21 PR21 1150 1068 0 U21 161 421 135202 2717) (and (headC 136 71 1 true p24 PR24 1150 1042 0 U24 161 1862 135970 1923) (and (headC 136 71 1 true p25 PR25 1150 1016 0 U25 140 1862 134758 1959) (and (headC 136 71 1 true p26 PR26 1150 1019 0 U26 140 1476 135093 1627) (headC 136 71 1 true p28 PR28 1150 1149 0 U28 182 3770 136322 2828))))))))))) = true := by decide +kernel
theorem g560_0 : gapC PR560 1150 1149 U560 0 30 = true := (and_t.mp ee24).1
theorem r363_0 : rightsC 71 360 PR363 1150 1149 U363 374 1149 2 [([], 4294967295)] = true := (and_t.mp (and_t.mp ee24).2).1
theorem h9 : headC 136 71 1 true p9 PR9 1150 998 0 U9 161 421 134744 3105 = true := (and_t.mp (and_t.mp (and_t.mp ee24).2).2).1
theorem h11 : headC 136 71 1 true p11 PR11 1150 1111 0 U11 182 420 137366 1746 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee24).2).2).2).1
theorem h14 : headC 136 71 1 true p14 PR14 1150 1076 0 U14 111 3924 137005 2072 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee24).2).2).2).2).1
theorem h15 : headC 136 71 1 true p15 PR15 1150 1034 0 U15 161 420 135443 2442 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee24).2).2).2).2).2).1
theorem h18 : headC 136 71 1 true p18 PR18 1150 989 0 U18 140 156 134630 2060 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee24).2).2).2).2).2).2).1
theorem h21 : headC 136 71 1 true p21 PR21 1150 1068 0 U21 161 421 135202 2717 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee24).2).2).2).2).2).2).2).1
theorem h24 : headC 136 71 1 true p24 PR24 1150 1042 0 U24 161 1862 135970 1923 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee24).2).2).2).2).2).2).2).2).1
theorem h25 : headC 136 71 1 true p25 PR25 1150 1016 0 U25 140 1862 134758 1959 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee24).2).2).2).2).2).2).2).2).2).1
theorem h26 : headC 136 71 1 true p26 PR26 1150 1019 0 U26 140 1476 135093 1627 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee24).2).2).2).2).2).2).2).2).2).2).1
theorem h28 : headC 136 71 1 true p28 PR28 1150 1149 0 U28 182 3770 136322 2828 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee24).2).2).2).2).2).2).2).2).2).2).2
theorem ee431 : and (gapC PR287 1150 1139 U287 0 528) (leftC 71 PR582 1150 1053 U582 1053 [] 2147483647) = true := by decide +kernel
theorem g287_0 : gapC PR287 1150 1139 U287 0 528 = true := (and_t.mp ee431).1
theorem l582_0 : leftC 71 PR582 1150 1053 U582 1053 [] 2147483647 = true := (and_t.mp ee431).2
theorem ee1035 : and (smallC 136 71 360 1 true p65 [([], 4294967295)] PR65 1150 1035 0 U65 177 3614 129087 1899) (rightsC 71 360 PR275 1150 1071 U275 161 2625 1614 [([], 4294967295)]) = true := by decide +kernel
theorem s65 : smallC 136 71 360 1 true p65 [([], 4294967295)] PR65 1150 1035 0 U65 177 3614 129087 1899 = true := (and_t.mp ee1035).1
theorem r275_0 : rightsC 71 360 PR275 1150 1071 U275 161 2625 1614 [([], 4294967295)] = true := (and_t.mp ee1035).2
theorem g467_486 : gapC PR467 1150 1149 U467 486 96 = true := by decide +kernel
theorem g135_152 : gapC PR135 1150 1149 U135 152 94 = true := by decide +kernel
end N7

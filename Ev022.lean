import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee49 : and (gapC PR213 1150 1084 U213 0 360) (and (headC 136 71 1 true p462 PR462 1066 1063 0 U462 235 158 115518 1740) (and (headC 136 71 1 true p465 PR465 1150 1043 0 U465 111 1110 136673 2371) (and (headC 136 71 1 true p466 PR466 1150 1020 0 U466 169 3974 132505 1916) (and (headC 136 71 1 true p467 PR467 1150 1149 0 U467 182 1734 137943 1207) (and (headC 136 71 1 true p468 PR468 1150 1097 0 U468 111 3902 137537 1561) (and (headC 136 71 1 true p469 PR469 1150 1038 0 U469 161 4759 136358 1531) (and (headC 136 71 1 true p471 PR471 1150 1041 0 U471 261 3720 133469 2123) (and (headC 136 71 1 true p473 PR473 1150 1021 0 U473 40 512 136371 2651) (and (headC 136 71 1 true p474 PR474 1150 1105 0 U474 182 4878 135792 3314) (and (headC 136 71 1 true p477 PR477 1150 1067 0 U477 232 3984 136189 1729) (headC 136 71 1 true p481 PR481 1150 1073 0 U481 111 174 136650 2424))))))))))) = true := by decide +kernel
theorem g213_0 : gapC PR213 1150 1084 U213 0 360 = true := (and_t.mp ee49).1
theorem h462 : headC 136 71 1 true p462 PR462 1066 1063 0 U462 235 158 115518 1740 = true := (and_t.mp (and_t.mp ee49).2).1
theorem h465 : headC 136 71 1 true p465 PR465 1150 1043 0 U465 111 1110 136673 2371 = true := (and_t.mp (and_t.mp (and_t.mp ee49).2).2).1
theorem h466 : headC 136 71 1 true p466 PR466 1150 1020 0 U466 169 3974 132505 1916 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee49).2).2).2).1
theorem h467 : headC 136 71 1 true p467 PR467 1150 1149 0 U467 182 1734 137943 1207 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee49).2).2).2).2).1
theorem h468 : headC 136 71 1 true p468 PR468 1150 1097 0 U468 111 3902 137537 1561 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee49).2).2).2).2).2).1
theorem h469 : headC 136 71 1 true p469 PR469 1150 1038 0 U469 161 4759 136358 1531 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee49).2).2).2).2).2).2).1
theorem h471 : headC 136 71 1 true p471 PR471 1150 1041 0 U471 261 3720 133469 2123 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee49).2).2).2).2).2).2).2).1
theorem h473 : headC 136 71 1 true p473 PR473 1150 1021 0 U473 40 512 136371 2651 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee49).2).2).2).2).2).2).2).2).1
theorem h474 : headC 136 71 1 true p474 PR474 1150 1105 0 U474 182 4878 135792 3314 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee49).2).2).2).2).2).2).2).2).2).1
theorem h477 : headC 136 71 1 true p477 PR477 1150 1067 0 U477 232 3984 136189 1729 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee49).2).2).2).2).2).2).2).2).2).2).1
theorem h481 : headC 136 71 1 true p481 PR481 1150 1073 0 U481 111 174 136650 2424 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee49).2).2).2).2).2).2).2).2).2).2).2
theorem ee821 : and (gapC PR612 1150 1224 U612 134 10) (gapC PR323 1150 1052 U323 566 274) = true := by decide +kernel
theorem g612_134 : gapC PR612 1150 1224 U612 134 10 = true := (and_t.mp ee821).1
theorem g323_566 : gapC PR323 1150 1052 U323 566 274 = true := (and_t.mp ee821).2
theorem ee899 : and (gapC PR363 1150 1149 U363 168 26) (rightsC 71 360 PR460 1066 1026 U460 219 4077 3678 [([], 4227858431), ([26], 4286578687)]) = true := by decide +kernel
theorem g363_168 : gapC PR363 1150 1149 U363 168 26 = true := (and_t.mp ee899).1
theorem r460_0 : rightsC 71 360 PR460 1066 1026 U460 219 4077 3678 [([], 4227858431), ([26], 4286578687)] = true := (and_t.mp ee899).2
theorem g198_0 : gapC PR198 1150 1078 U198 0 416 = true := by decide +kernel
theorem g612_599 : gapC PR612 1150 1224 U612 599 75 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee52 : and (gapC PR376 1150 987 U376 0 639) (and (headC 136 71 1 true p513 PR513 1150 1078 0 U513 111 1284 137264 1815) (and (headC 136 71 1 true p514 PR514 1150 1041 0 U514 111 444 136727 2315) (and (headC 136 71 1 true p516 PR516 1150 982 0 U516 182 530 136591 2392) (and (headC 136 71 1 true p519 PR519 1150 1075 0 U519 111 3206 136581 2495) (and (headC 136 71 1 true p520 PR520 1150 1042 0 U520 111 3207 136557 2486) (and (headC 136 71 1 true p521 PR521 1150 1068 0 U521 111 3207 136691 2378) (and (headC 136 71 1 true p522 PR522 1150 1040 0 U522 140 750 134478 2263) (and (headC 136 71 1 true p523 PR523 1150 1087 0 U523 161 1262 135815 2123) (and (headC 136 71 1 true p524 PR524 1150 1100 0 U524 111 3206 136714 2387) (and (headC 136 71 1 true p529 PR529 1150 1095 0 U529 169 2263 132369 2127) (headC 136 71 1 true p533 PR533 1150 1066 0 U533 232 1016 136305 1612))))))))))) = true := by decide +kernel
theorem g376_0 : gapC PR376 1150 987 U376 0 639 = true := (and_t.mp ee52).1
theorem h513 : headC 136 71 1 true p513 PR513 1150 1078 0 U513 111 1284 137264 1815 = true := (and_t.mp (and_t.mp ee52).2).1
theorem h514 : headC 136 71 1 true p514 PR514 1150 1041 0 U514 111 444 136727 2315 = true := (and_t.mp (and_t.mp (and_t.mp ee52).2).2).1
theorem h516 : headC 136 71 1 true p516 PR516 1150 982 0 U516 182 530 136591 2392 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee52).2).2).2).1
theorem h519 : headC 136 71 1 true p519 PR519 1150 1075 0 U519 111 3206 136581 2495 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee52).2).2).2).2).1
theorem h520 : headC 136 71 1 true p520 PR520 1150 1042 0 U520 111 3207 136557 2486 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee52).2).2).2).2).2).1
theorem h521 : headC 136 71 1 true p521 PR521 1150 1068 0 U521 111 3207 136691 2378 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee52).2).2).2).2).2).2).1
theorem h522 : headC 136 71 1 true p522 PR522 1150 1040 0 U522 140 750 134478 2263 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee52).2).2).2).2).2).2).2).1
theorem h523 : headC 136 71 1 true p523 PR523 1150 1087 0 U523 161 1262 135815 2123 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee52).2).2).2).2).2).2).2).2).1
theorem h524 : headC 136 71 1 true p524 PR524 1150 1100 0 U524 111 3206 136714 2387 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee52).2).2).2).2).2).2).2).2).2).1
theorem h529 : headC 136 71 1 true p529 PR529 1150 1095 0 U529 169 2263 132369 2127 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee52).2).2).2).2).2).2).2).2).2).2).1
theorem h533 : headC 136 71 1 true p533 PR533 1150 1066 0 U533 232 1016 136305 1612 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee52).2).2).2).2).2).2).2).2).2).2).2
theorem ee482 : and (gapC PR308 1150 1004 U308 0 840) (gapC PR430 1150 979 U430 799 41) = true := by decide +kernel
theorem g308_0 : gapC PR308 1150 1004 U308 0 840 = true := (and_t.mp ee482).1
theorem g430_799 : gapC PR430 1150 979 U430 799 41 = true := (and_t.mp ee482).2
theorem ee706 : and (gapC PR579 1150 1070 U579 492 348) (leftC 71 PR52 1150 1149 U52 1149 [] 2147483647) = true := by decide +kernel
theorem g579_492 : gapC PR579 1150 1070 U579 492 348 = true := (and_t.mp ee706).1
theorem l52_0 : leftC 71 PR52 1150 1149 U52 1149 [] 2147483647 = true := (and_t.mp ee706).2
theorem g321_392 : gapC PR321 1090 1016 U321 392 390 = true := by decide +kernel
theorem g560_252 : gapC PR560 1150 1149 U560 252 33 = true := by decide +kernel
end N7

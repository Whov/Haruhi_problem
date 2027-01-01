import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee54 : and (gapC PR214 1150 1076 U214 0 423) (and (headC 136 71 1 true p561 PR561 1150 975 0 U561 182 2556 137076 1900) (and (headC 136 71 1 true p562 PR562 1150 1069 0 U562 111 1736 137438 1632) (and (headC 136 71 1 true p570 PR570 1150 1149 0 U570 182 1620 138144 1006) (and (headC 136 71 1 true p572 PR572 1150 1145 0 U572 140 62 135312 1534) (and (headC 136 71 1 true p576 PR576 1150 1008 0 U576 111 248 137102 1907) (and (headC 136 71 1 true p579 PR579 1150 1070 0 U579 182 4775 137176 1895) (and (headC 136 71 1 true p580 PR580 1150 1081 0 U580 169 1878 129767 4715) (and (headC 136 71 1 true p581 PR581 1150 1102 0 U581 182 302 136216 2887) (and (headC 136 71 1 true p582 PR582 1150 1053 0 U582 119 1500 133577 2027) (and (headC 136 71 1 true p583 PR583 1150 1007 0 U583 190 1160 133308 2250) (headC 136 71 1 true p586 PR586 1150 1040 0 U586 161 420 135434 2457))))))))))) = true := by decide +kernel
theorem g214_0 : gapC PR214 1150 1076 U214 0 423 = true := (and_t.mp ee54).1
theorem h561 : headC 136 71 1 true p561 PR561 1150 975 0 U561 182 2556 137076 1900 = true := (and_t.mp (and_t.mp ee54).2).1
theorem h562 : headC 136 71 1 true p562 PR562 1150 1069 0 U562 111 1736 137438 1632 = true := (and_t.mp (and_t.mp (and_t.mp ee54).2).2).1
theorem h570 : headC 136 71 1 true p570 PR570 1150 1149 0 U570 182 1620 138144 1006 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee54).2).2).2).1
theorem h572 : headC 136 71 1 true p572 PR572 1150 1145 0 U572 140 62 135312 1534 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee54).2).2).2).2).1
theorem h576 : headC 136 71 1 true p576 PR576 1150 1008 0 U576 111 248 137102 1907 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee54).2).2).2).2).2).1
theorem h579 : headC 136 71 1 true p579 PR579 1150 1070 0 U579 182 4775 137176 1895 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee54).2).2).2).2).2).2).1
theorem h580 : headC 136 71 1 true p580 PR580 1150 1081 0 U580 169 1878 129767 4715 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee54).2).2).2).2).2).2).2).1
theorem h581 : headC 136 71 1 true p581 PR581 1150 1102 0 U581 182 302 136216 2887 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee54).2).2).2).2).2).2).2).2).1
theorem h582 : headC 136 71 1 true p582 PR582 1150 1053 0 U582 119 1500 133577 2027 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee54).2).2).2).2).2).2).2).2).2).1
theorem h583 : headC 136 71 1 true p583 PR583 1150 1007 0 U583 190 1160 133308 2250 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee54).2).2).2).2).2).2).2).2).2).2).1
theorem h586 : headC 136 71 1 true p586 PR586 1150 1040 0 U586 161 420 135434 2457 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee54).2).2).2).2).2).2).2).2).2).2).2
theorem ee537 : and (gapC PR47 1150 957 U47 0 840) (gapC PR72 1150 1033 U72 754 86) = true := by decide +kernel
theorem g47_0 : gapC PR47 1150 957 U47 0 840 = true := (and_t.mp ee537).1
theorem g72_754 : gapC PR72 1150 1033 U72 754 86 = true := (and_t.mp ee537).2
theorem ee1011 : and (smallC 136 71 360 1 true p130 [([], 4294967295)] PR130 1150 932 0 U130 206 1560 125987 2596) (rightsC 71 360 PR247 1150 1001 U247 111 3303 3806 [([], 3758096383)]) = true := by decide +kernel
theorem s130 : smallC 136 71 360 1 true p130 [([], 4294967295)] PR130 1150 932 0 U130 206 1560 125987 2596 = true := (and_t.mp ee1011).1
theorem r247_0 : rightsC 71 360 PR247 1150 1001 U247 111 3303 3806 [([], 3758096383)] = true := (and_t.mp ee1011).2
theorem g539_0 : gapC PR539 1150 1052 U539 0 401 = true := by decide +kernel
theorem g310_387 : gapC PR310 1150 1126 U310 387 453 = true := by decide +kernel
end N7

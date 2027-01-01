import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee28 : and (gapC PR72 1150 1033 U72 0 754) (and (headC 136 71 1 true p102 PR102 1150 1149 0 U102 182 3050 136774 2376) (and (headC 136 71 1 true p103 PR103 1150 968 0 U103 98 1032 132464 1905) (and (headC 136 71 1 true p106 PR106 982 898 0 U106 261 1538 113401 2392) (and (headC 136 71 1 true p109 PR109 1090 988 0 U109 211 4688 127439 2170) (and (headC 136 71 1 true p112 PR112 1150 1129 0 U112 111 1615 136932 2198) (and (headC 136 71 1 true p115 PR115 1150 1067 0 U115 211 4688 134013 2755) (and (headC 136 71 1 true p116 PR116 1150 1029 0 U116 182 3052 136245 2785) (and (headC 136 71 1 true p117 PR117 1150 1045 0 U117 98 1056 132331 2115) (and (headC 136 71 1 true p118 PR118 1150 1106 0 U118 190 1734 133248 2409) (and (headC 136 71 1 true p119 PR119 1150 1072 0 U119 119 1470 133353 2270) (headC 136 71 1 true p123 PR123 1150 1008 0 U123 119 1470 133474 2085))))))))))) = true := by decide +kernel
theorem g72_0 : gapC PR72 1150 1033 U72 0 754 = true := (and_t.mp ee28).1
theorem h102 : headC 136 71 1 true p102 PR102 1150 1149 0 U102 182 3050 136774 2376 = true := (and_t.mp (and_t.mp ee28).2).1
theorem h103 : headC 136 71 1 true p103 PR103 1150 968 0 U103 98 1032 132464 1905 = true := (and_t.mp (and_t.mp (and_t.mp ee28).2).2).1
theorem h106 : headC 136 71 1 true p106 PR106 982 898 0 U106 261 1538 113401 2392 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee28).2).2).2).1
theorem h109 : headC 136 71 1 true p109 PR109 1090 988 0 U109 211 4688 127439 2170 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee28).2).2).2).2).1
theorem h112 : headC 136 71 1 true p112 PR112 1150 1129 0 U112 111 1615 136932 2198 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee28).2).2).2).2).2).1
theorem h115 : headC 136 71 1 true p115 PR115 1150 1067 0 U115 211 4688 134013 2755 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee28).2).2).2).2).2).2).1
theorem h116 : headC 136 71 1 true p116 PR116 1150 1029 0 U116 182 3052 136245 2785 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee28).2).2).2).2).2).2).2).1
theorem h117 : headC 136 71 1 true p117 PR117 1150 1045 0 U117 98 1056 132331 2115 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee28).2).2).2).2).2).2).2).2).1
theorem h118 : headC 136 71 1 true p118 PR118 1150 1106 0 U118 190 1734 133248 2409 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee28).2).2).2).2).2).2).2).2).2).1
theorem h119 : headC 136 71 1 true p119 PR119 1150 1072 0 U119 119 1470 133353 2270 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee28).2).2).2).2).2).2).2).2).2).2).1
theorem h123 : headC 136 71 1 true p123 PR123 1150 1008 0 U123 119 1470 133474 2085 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee28).2).2).2).2).2).2).2).2).2).2).2
theorem ee420 : and (gapC PR290 1150 1138 U290 240 148) (leftC 71 PR244 1150 1111 U244 1111 [] 2147483647) = true := by decide +kernel
theorem g290_240 : gapC PR290 1150 1138 U290 240 148 = true := (and_t.mp ee420).1
theorem l244_0 : leftC 71 PR244 1150 1111 U244 1111 [] 2147483647 = true := (and_t.mp ee420).2
theorem ee1093 : and (gapC PR452 1150 1149 U452 575 265) (smallC 136 71 360 1 true p20 [([], 4294967295)] PR20 1150 942 0 U20 140 420 132124 4519) = true := by decide +kernel
theorem g452_575 : gapC PR452 1150 1149 U452 575 265 = true := (and_t.mp ee1093).1
theorem s20 : smallC 136 71 360 1 true p20 [([], 4294967295)] PR20 1150 942 0 U20 140 420 132124 4519 = true := (and_t.mp ee1093).2
theorem g450_360 : gapC PR450 1150 1123 U450 360 342 = true := by decide +kernel
theorem g245_366 : gapC PR245 1150 1139 U245 366 474 = true := by decide +kernel
end N7

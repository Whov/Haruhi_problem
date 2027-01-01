import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee33 : and (gapC PR318 1150 1129 U318 434 179) (and (headC 136 71 1 true p207 PR207 1150 983 0 U207 98 4022 131654 2730) (and (headC 136 71 1 true p209 PR209 1150 1106 0 U209 211 1734 134550 2257) (and (headC 136 71 1 true p211 PR211 1090 1082 0 U211 161 1470 129002 1791) (and (headC 136 71 1 true p213 PR213 1150 1084 0 U213 119 4022 133669 1966) (and (headC 136 71 1 true p214 PR214 1150 1076 0 U214 190 1734 132813 2814) (and (headC 136 71 1 true p215 PR215 1066 1065 0 U215 324 386 127651 1335) (and (headC 136 71 1 true p216 PR216 1150 1011 0 U216 182 3774 136588 2424) (and (headC 136 71 1 true p217 PR217 1150 1149 0 U217 111 1250 137991 1159) (and (headC 136 71 1 true p218 PR218 1150 1137 0 U218 211 4398 134452 2386) (and (headC 136 71 1 true p219 PR219 1150 1069 0 U219 40 1638 134299 4771) (headC 136 71 1 true p220 PR220 1150 1126 0 U220 190 1490 133743 1934))))))))))) = true := by decide +kernel
theorem g318_434 : gapC PR318 1150 1129 U318 434 179 = true := (and_t.mp ee33).1
theorem h207 : headC 136 71 1 true p207 PR207 1150 983 0 U207 98 4022 131654 2730 = true := (and_t.mp (and_t.mp ee33).2).1
theorem h209 : headC 136 71 1 true p209 PR209 1150 1106 0 U209 211 1734 134550 2257 = true := (and_t.mp (and_t.mp (and_t.mp ee33).2).2).1
theorem h211 : headC 136 71 1 true p211 PR211 1090 1082 0 U211 161 1470 129002 1791 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee33).2).2).2).1
theorem h213 : headC 136 71 1 true p213 PR213 1150 1084 0 U213 119 4022 133669 1966 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee33).2).2).2).2).1
theorem h214 : headC 136 71 1 true p214 PR214 1150 1076 0 U214 190 1734 132813 2814 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee33).2).2).2).2).2).1
theorem h215 : headC 136 71 1 true p215 PR215 1066 1065 0 U215 324 386 127651 1335 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee33).2).2).2).2).2).2).1
theorem h216 : headC 136 71 1 true p216 PR216 1150 1011 0 U216 182 3774 136588 2424 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee33).2).2).2).2).2).2).2).1
theorem h217 : headC 136 71 1 true p217 PR217 1150 1149 0 U217 111 1250 137991 1159 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee33).2).2).2).2).2).2).2).2).1
theorem h218 : headC 136 71 1 true p218 PR218 1150 1137 0 U218 211 4398 134452 2386 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee33).2).2).2).2).2).2).2).2).2).1
theorem h219 : headC 136 71 1 true p219 PR219 1150 1069 0 U219 40 1638 134299 4771 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee33).2).2).2).2).2).2).2).2).2).2).1
theorem h220 : headC 136 71 1 true p220 PR220 1150 1126 0 U220 190 1490 133743 1934 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee33).2).2).2).2).2).2).2).2).2).2).2
theorem ee738 : and (gapC PR447 1150 1054 U447 0 840) (gapC PR36 1150 981 U36 665 175) = true := by decide +kernel
theorem g447_0 : gapC PR447 1150 1054 U447 0 840 = true := (and_t.mp ee738).1
theorem g36_665 : gapC PR36 1150 981 U36 665 175 = true := (and_t.mp ee738).2
theorem ee1100 : and (smallC 136 71 360 1 true p545 [([], 4294967295)] PR545 1150 951 0 U545 169 3678 131807 2545) (rightsC 71 360 PR271 1150 1066 U271 211 1807 888 [([], 4294967295)]) = true := by decide +kernel
theorem s545 : smallC 136 71 360 1 true p545 [([], 4294967295)] PR545 1150 951 0 U545 169 3678 131807 2545 = true := (and_t.mp ee1100).1
theorem r271_0 : rightsC 71 360 PR271 1150 1066 U271 211 1807 888 [([], 4294967295)] = true := (and_t.mp ee1100).2
theorem g273_0 : gapC PR273 1150 1059 U273 0 495 = true := by decide +kernel
theorem r231_0 : rightsC 71 360 PR231 1150 1148 U231 140 2072 1470 [([27], 4294967295)] = true := by decide +kernel
end N7

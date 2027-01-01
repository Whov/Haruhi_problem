import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee524 : and (gapC PR135 1150 1149 U135 294 32) (leftC 71 PR442 1150 1103 U442 1103 [] 2147483647) = true := by decide +kernel
theorem g135_294 : gapC PR135 1150 1149 U135 294 32 = true := (and_t.mp ee524).1
theorem l442_0 : leftC 71 PR442 1150 1103 U442 1103 [] 2147483647 = true := (and_t.mp ee524).2
theorem ee695 : and (gapC PR152 1150 1039 U152 370 470) (gapC PR583 1150 1007 U583 715 125) = true := by decide +kernel
theorem g152_370 : gapC PR152 1150 1039 U152 370 470 = true := (and_t.mp ee695).1
theorem g583_715 : gapC PR583 1150 1007 U583 715 125 = true := (and_t.mp ee695).2
theorem ee768 : and (rightsC 71 360 PR75 1150 1149 U75 111 2549 1638 [([29, 29], 3758096383), ([], 3758096383)]) (gapC PR48 1150 962 U48 708 132) = true := by decide +kernel
theorem r75_1 : rightsC 71 360 PR75 1150 1149 U75 111 2549 1638 [([29, 29], 3758096383), ([], 3758096383)] = true := (and_t.mp ee768).1
theorem g48_708 : gapC PR48 1150 962 U48 708 132 = true := (and_t.mp ee768).2
theorem ee1118 : and (smallC 136 71 360 1 true p210 [([], 4294967295)] PR210 1150 951 0 U210 190 1742 132032 3470) (rightsC 71 360 PR325 1150 1096 U325 111 3713 134 [([29, 29], 3758096383)]) = true := by decide +kernel
theorem s210 : smallC 136 71 360 1 true p210 [([], 4294967295)] PR210 1150 951 0 U210 190 1742 132032 3470 = true := (and_t.mp ee1118).1
theorem r325_1 : rightsC 71 360 PR325 1150 1096 U325 111 3713 134 [([29, 29], 3758096383)] = true := (and_t.mp ee1118).2
theorem g123_0 : gapC PR123 1150 1008 U123 0 533 = true := by decide +kernel
theorem g363_486 : gapC PR363 1150 1149 U363 486 18 = true := by decide +kernel
end N7

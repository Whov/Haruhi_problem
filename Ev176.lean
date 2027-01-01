import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee629 : and (gapC PR450 1150 1123 U450 0 360) (rightsC 71 360 PR174 1066 995 U174 119 3396 1158 [([29], 3758096383), ([29, 29], 4160749567), ([29, 29, 27], 3758096383), ([], 3623878655)]) = true := by decide +kernel
theorem g450_0 : gapC PR450 1150 1123 U450 0 360 = true := (and_t.mp ee629).1
theorem r174_0 : rightsC 71 360 PR174 1066 995 U174 119 3396 1158 [([29], 3758096383), ([29, 29], 4160749567), ([29, 29, 27], 3758096383), ([], 3623878655)] = true := (and_t.mp ee629).2
theorem ee676 : and (gapC PR458 1150 1042 U458 350 490) (gapC PR600 1150 991 U600 744 96) = true := by decide +kernel
theorem g458_350 : gapC PR458 1150 1042 U458 350 490 = true := (and_t.mp ee676).1
theorem g600_744 : gapC PR600 1150 991 U600 744 96 = true := (and_t.mp ee676).2
theorem ee555 : and (gapC PR318 1150 1129 U318 0 134) (leftC 71 PR474 1150 1105 U474 1105 [] 2147483647) = true := by decide +kernel
theorem g318_0 : gapC PR318 1150 1129 U318 0 134 = true := (and_t.mp ee555).1
theorem l474_0 : leftC 71 PR474 1150 1105 U474 1105 [] 2147483647 = true := (and_t.mp ee555).2
theorem ee606 : and (gapC PR290 1150 1138 U290 496 344) (gapP PR215 1066 1065 U215 152 4 [29, 29] 1610612735) = true := by decide +kernel
theorem g290_496 : gapC PR290 1150 1138 U290 496 344 = true := (and_t.mp ee606).1
theorem g215_152_4_2 : gapP PR215 1066 1065 U215 152 4 [29, 29] 1610612735 = true := (and_t.mp ee606).2
theorem g363_558 : gapC PR363 1150 1149 U363 558 120 = true := by decide +kernel
end N7

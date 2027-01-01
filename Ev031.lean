import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee21 : and (gapC PR176 1150 1074 U176 0 656) (and (leftC 71 PR106 982 898 U106 898 [] 2147483647) (and (leftC 71 PR109 1090 988 U109 988 [] 2147483647) (and (leftC 71 PR112 1150 1129 U112 1129 [] 2147483647) (and (leftC 71 PR115 1150 1067 U115 1067 [] 2147483647) (and (leftC 71 PR116 1150 1029 U116 1029 [] 2147483647) (leftC 71 PR117 1150 1045 U117 1045 [] 2147483647)))))) = true := by decide +kernel
theorem g176_0 : gapC PR176 1150 1074 U176 0 656 = true := (and_t.mp ee21).1
theorem l106_0 : leftC 71 PR106 982 898 U106 898 [] 2147483647 = true := (and_t.mp (and_t.mp ee21).2).1
theorem l109_0 : leftC 71 PR109 1090 988 U109 988 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp ee21).2).2).1
theorem l112_0 : leftC 71 PR112 1150 1129 U112 1129 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee21).2).2).2).1
theorem l115_0 : leftC 71 PR115 1150 1067 U115 1067 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee21).2).2).2).2).1
theorem l116_0 : leftC 71 PR116 1150 1029 U116 1029 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee21).2).2).2).2).2).1
theorem l117_0 : leftC 71 PR117 1150 1045 U117 1045 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee21).2).2).2).2).2).2
theorem ee494 : and (gapC PR303 1150 1149 U303 518 55) (leftC 71 PR171 1150 1072 U171 1072 [] 2147483647) = true := by decide +kernel
theorem g303_518 : gapC PR303 1150 1149 U303 518 55 = true := (and_t.mp ee494).1
theorem l171_0 : leftC 71 PR171 1150 1072 U171 1072 [] 2147483647 = true := (and_t.mp ee494).2
theorem ee854 : and (gapC PR288 1150 1073 U288 398 442) (smallC 136 71 360 1 true p55 [([], 4294967295)] PR55 1150 864 0 U55 140 4994 130694 5871) = true := by decide +kernel
theorem g288_398 : gapC PR288 1150 1073 U288 398 442 = true := (and_t.mp ee854).1
theorem s55 : smallC 136 71 360 1 true p55 [([], 4294967295)] PR55 1150 864 0 U55 140 4994 130694 5871 = true := (and_t.mp ee854).2
theorem g385_0 : gapC PR385 1150 1148 U385 0 368 = true := by decide +kernel
theorem g610_560 : gapC PR610 1150 1149 U610 560 10 = true := by decide +kernel
end N7

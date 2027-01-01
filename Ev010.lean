import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee34 : and (gapC PR431 1150 1070 U431 0 530) (and (headC 136 71 1 true p222 PR222 1150 1122 0 U222 161 1470 136310 1663) (and (headC 136 71 1 true p223 PR223 1150 1085 0 U223 190 290 132265 3371) (and (headC 136 71 1 true p224 PR224 1150 1117 0 U224 69 536 134922 1896) (and (headC 136 71 1 true p225 PR225 1150 1142 0 U225 140 4022 135190 1653) (and (headC 136 71 1 true p228 PR228 1150 1025 0 U228 111 2966 136458 2568) (and (headC 136 71 1 true p229 PR229 1150 1082 0 U229 211 1734 134568 2215) (and (headC 136 71 1 true p230 PR230 1150 1085 0 U230 190 1734 133074 2562) (and (headC 136 71 1 true p231 PR231 1150 1148 0 U231 140 1470 134777 2072) (and (headC 136 71 1 true p233 PR233 1150 1085 0 U233 190 1734 133074 2562) (and (headC 136 71 1 true p235 PR235 1150 1134 0 U235 111 3084 136682 2453) (headC 136 71 1 true p239 PR239 1150 1123 0 U239 190 986 133762 1912))))))))))) = true := by decide +kernel
theorem g431_0 : gapC PR431 1150 1070 U431 0 530 = true := (and_t.mp ee34).1
theorem h222 : headC 136 71 1 true p222 PR222 1150 1122 0 U222 161 1470 136310 1663 = true := (and_t.mp (and_t.mp ee34).2).1
theorem h223 : headC 136 71 1 true p223 PR223 1150 1085 0 U223 190 290 132265 3371 = true := (and_t.mp (and_t.mp (and_t.mp ee34).2).2).1
theorem h224 : headC 136 71 1 true p224 PR224 1150 1117 0 U224 69 536 134922 1896 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee34).2).2).2).1
theorem h225 : headC 136 71 1 true p225 PR225 1150 1142 0 U225 140 4022 135190 1653 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee34).2).2).2).2).1
theorem h228 : headC 136 71 1 true p228 PR228 1150 1025 0 U228 111 2966 136458 2568 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee34).2).2).2).2).2).1
theorem h229 : headC 136 71 1 true p229 PR229 1150 1082 0 U229 211 1734 134568 2215 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee34).2).2).2).2).2).2).1
theorem h230 : headC 136 71 1 true p230 PR230 1150 1085 0 U230 190 1734 133074 2562 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee34).2).2).2).2).2).2).2).1
theorem h231 : headC 136 71 1 true p231 PR231 1150 1148 0 U231 140 1470 134777 2072 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee34).2).2).2).2).2).2).2).2).1
theorem h233 : headC 136 71 1 true p233 PR233 1150 1085 0 U233 190 1734 133074 2562 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee34).2).2).2).2).2).2).2).2).2).1
theorem h235 : headC 136 71 1 true p235 PR235 1150 1134 0 U235 111 3084 136682 2453 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee34).2).2).2).2).2).2).2).2).2).2).1
theorem h239 : headC 136 71 1 true p239 PR239 1150 1123 0 U239 190 986 133762 1912 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee34).2).2).2).2).2).2).2).2).2).2).2
theorem ee560 : and (rightsC 71 360 PR533 1150 1066 U533 232 1612 1016 [([], 4294967295)]) (leftC 71 PR519 1150 1075 U519 1075 [] 2147483647) = true := by decide +kernel
theorem r533_0 : rightsC 71 360 PR533 1150 1066 U533 232 1612 1016 [([], 4294967295)] = true := (and_t.mp ee560).1
theorem l519_0 : leftC 71 PR519 1150 1075 U519 1075 [] 2147483647 = true := (and_t.mp ee560).2
theorem ee855 : and (gapC PR612 1150 1224 U612 128 6) (smallC 136 71 360 1 true p501 [([], 4294967295)] PR501 1150 864 0 U501 140 4994 130694 5871) = true := by decide +kernel
theorem g612_128 : gapC PR612 1150 1224 U612 128 6 = true := (and_t.mp ee855).1
theorem s501 : smallC 136 71 360 1 true p501 [([], 4294967295)] PR501 1150 864 0 U501 140 4994 130694 5871 = true := (and_t.mp ee855).2
theorem g21_0 : gapC PR21 1150 1068 U21 0 566 = true := by decide +kernel
theorem g215_704 : gapC PR215 1066 1065 U215 704 87 = true := by decide +kernel
end N7

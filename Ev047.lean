import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1152 : and (deadC 71 360 p985 U985 220 710) (and (deadC 71 360 p1021 U1021 220 710) (and (deadC 71 360 p759 U759 9 1284) (and (deadC 71 360 p627 U627 32 100) (and (deadC 71 360 p768 U768 14 2984) (and (deadC 71 360 p831 U831 185 2358) (and (deadC 71 360 p1074 U1074 272 3451) (and (deadC 71 360 p1097 U1097 272 3451) (and (deadC 71 360 p748 U748 6 2636) (and (deadC 71 360 p1060 U1060 80 4403) (and (deadC 71 360 p1083 U1083 80 4403) (deadC 71 360 p791 U791 154 1919))))))))))) = true := by decide +kernel
theorem s985 : deadC 71 360 p985 U985 220 710 = true := (and_t.mp ee1152).1
theorem s1021 : deadC 71 360 p1021 U1021 220 710 = true := (and_t.mp (and_t.mp ee1152).2).1
theorem s759 : deadC 71 360 p759 U759 9 1284 = true := (and_t.mp (and_t.mp (and_t.mp ee1152).2).2).1
theorem s627 : deadC 71 360 p627 U627 32 100 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1152).2).2).2).1
theorem s768 : deadC 71 360 p768 U768 14 2984 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1152).2).2).2).2).1
theorem s831 : deadC 71 360 p831 U831 185 2358 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1152).2).2).2).2).2).1
theorem s1074 : deadC 71 360 p1074 U1074 272 3451 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1152).2).2).2).2).2).2).1
theorem s1097 : deadC 71 360 p1097 U1097 272 3451 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1152).2).2).2).2).2).2).2).1
theorem s748 : deadC 71 360 p748 U748 6 2636 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1152).2).2).2).2).2).2).2).2).1
theorem s1060 : deadC 71 360 p1060 U1060 80 4403 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1152).2).2).2).2).2).2).2).2).2).1
theorem s1083 : deadC 71 360 p1083 U1083 80 4403 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1152).2).2).2).2).2).2).2).2).2).2).1
theorem s791 : deadC 71 360 p791 U791 154 1919 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1152).2).2).2).2).2).2).2).2).2).2).2
theorem ee419 : and (gapC PR52 1150 1149 U52 0 206) (leftC 71 PR259 1150 1047 U259 1047 [] 2147483647) = true := by decide +kernel
theorem g52_0 : gapC PR52 1150 1149 U52 0 206 = true := (and_t.mp ee419).1
theorem l259_0 : leftC 71 PR259 1150 1047 U259 1047 [] 2147483647 = true := (and_t.mp ee419).2
theorem ee853 : and (gapC PR128 1066 1015 U128 0 840) (rightsC 71 360 PR116 1150 1029 U116 182 2785 3052 [([], 4294967295)]) = true := by decide +kernel
theorem g128_0 : gapC PR128 1066 1015 U128 0 840 = true := (and_t.mp ee853).1
theorem r116_0 : rightsC 71 360 PR116 1150 1029 U116 182 2785 3052 [([], 4294967295)] = true := (and_t.mp ee853).2
theorem g379_0 : gapC PR379 1150 1077 U379 0 649 = true := by decide +kernel
theorem g222_218 : gapC PR222 1150 1122 U222 218 143 = true := by decide +kernel
end N7

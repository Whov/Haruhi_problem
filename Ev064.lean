import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1169 : and (deadC 71 360 p877 U877 43 4241) (and (deadC 71 360 p921 U921 43 4241) (and (deadC 71 360 p639 U639 111 3924) (and (deadC 71 360 p888 U888 86 3551) (and (deadC 71 360 p932 U932 86 3551) (and (deadC 71 360 p968 U968 86 3551) (and (deadC 71 360 p1004 U1004 86 3551) (and (deadC 71 360 p1062 U1062 54 5005) (and (deadC 71 360 p1085 U1085 54 5005) (and (deadC 71 360 p1055 U1055 214 1095) (and (deadC 71 360 p1078 U1078 214 1095) (deadC 71 360 p793 U793 251 2679))))))))))) = true := by decide +kernel
theorem s877 : deadC 71 360 p877 U877 43 4241 = true := (and_t.mp ee1169).1
theorem s921 : deadC 71 360 p921 U921 43 4241 = true := (and_t.mp (and_t.mp ee1169).2).1
theorem s639 : deadC 71 360 p639 U639 111 3924 = true := (and_t.mp (and_t.mp (and_t.mp ee1169).2).2).1
theorem s888 : deadC 71 360 p888 U888 86 3551 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1169).2).2).2).1
theorem s932 : deadC 71 360 p932 U932 86 3551 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1169).2).2).2).2).1
theorem s968 : deadC 71 360 p968 U968 86 3551 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1169).2).2).2).2).2).1
theorem s1004 : deadC 71 360 p1004 U1004 86 3551 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1169).2).2).2).2).2).2).1
theorem s1062 : deadC 71 360 p1062 U1062 54 5005 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1169).2).2).2).2).2).2).2).1
theorem s1085 : deadC 71 360 p1085 U1085 54 5005 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1169).2).2).2).2).2).2).2).2).1
theorem s1055 : deadC 71 360 p1055 U1055 214 1095 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1169).2).2).2).2).2).2).2).2).2).1
theorem s1078 : deadC 71 360 p1078 U1078 214 1095 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1169).2).2).2).2).2).2).2).2).2).2).1
theorem s793 : deadC 71 360 p793 U793 251 2679 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1169).2).2).2).2).2).2).2).2).2).2).2
theorem ee760 : and (gapC PR560 1150 1149 U560 300 14) (gapC PR241 970 950 U241 712 128) = true := by decide +kernel
theorem g560_300 : gapC PR560 1150 1149 U560 300 14 = true := (and_t.mp ee760).1
theorem g241_712 : gapC PR241 970 950 U241 712 128 = true := (and_t.mp ee760).2
theorem ee1046 : and (rightsC 71 360 PR248 1150 1074 U248 211 2062 4008 [([], 4294967295)]) (rightsC 71 360 PR138 1150 986 U138 119 2232 1470 [([], 4294967295)]) = true := by decide +kernel
theorem r248_0 : rightsC 71 360 PR248 1150 1074 U248 211 2062 4008 [([], 4294967295)] = true := (and_t.mp ee1046).1
theorem r138_0 : rightsC 71 360 PR138 1150 986 U138 119 2232 1470 [([], 4294967295)] = true := (and_t.mp ee1046).2
theorem g231_0 : gapC PR231 1150 1148 U231 0 325 = true := by decide +kernel
theorem g607_495 : gapC PR607 1150 1108 U607 495 220 = true := by decide +kernel
end N7

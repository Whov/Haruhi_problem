import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1153 : and (deadC 71 360 p814 U814 154 1919) (and (deadC 71 360 p1061 U1061 59 4348) (and (deadC 71 360 p1084 U1084 59 4348) (and (deadC 71 360 p889 U889 65 3593) (and (deadC 71 360 p933 U933 65 3593) (and (deadC 71 360 p969 U969 65 3593) (and (deadC 71 360 p1005 U1005 65 3593) (and (deadC 71 360 p731 U731 59 2397) (and (deadC 71 360 p983 U983 78 1582) (and (deadC 71 360 p1019 U1019 78 1582) (and (deadC 71 360 p903 U903 78 1582) (deadC 71 360 p947 U947 78 1582))))))))))) = true := by decide +kernel
theorem s814 : deadC 71 360 p814 U814 154 1919 = true := (and_t.mp ee1153).1
theorem s1061 : deadC 71 360 p1061 U1061 59 4348 = true := (and_t.mp (and_t.mp ee1153).2).1
theorem s1084 : deadC 71 360 p1084 U1084 59 4348 = true := (and_t.mp (and_t.mp (and_t.mp ee1153).2).2).1
theorem s889 : deadC 71 360 p889 U889 65 3593 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1153).2).2).2).1
theorem s933 : deadC 71 360 p933 U933 65 3593 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1153).2).2).2).2).1
theorem s969 : deadC 71 360 p969 U969 65 3593 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1153).2).2).2).2).2).1
theorem s1005 : deadC 71 360 p1005 U1005 65 3593 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1153).2).2).2).2).2).2).1
theorem s731 : deadC 71 360 p731 U731 59 2397 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1153).2).2).2).2).2).2).2).1
theorem s983 : deadC 71 360 p983 U983 78 1582 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1153).2).2).2).2).2).2).2).2).1
theorem s1019 : deadC 71 360 p1019 U1019 78 1582 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1153).2).2).2).2).2).2).2).2).2).1
theorem s903 : deadC 71 360 p903 U903 78 1582 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1153).2).2).2).2).2).2).2).2).2).2).1
theorem s947 : deadC 71 360 p947 U947 78 1582 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1153).2).2).2).2).2).2).2).2).2).2).2
theorem ee502 : and (gapC PR215 1066 1065 U215 120 30) (leftC 71 PR288 1150 1073 U288 1073 [] 2147483647) = true := by decide +kernel
theorem g215_120 : gapC PR215 1066 1065 U215 120 30 = true := (and_t.mp ee502).1
theorem l288_0 : leftC 71 PR288 1150 1073 U288 1073 [] 2147483647 = true := (and_t.mp ee502).2
theorem ee1062 : and (gapC PR484 1150 1011 U484 419 421) (rightsC 71 360 PR235 1150 1134 U235 111 2453 3084 [([], 4294967295)]) = true := by decide +kernel
theorem g484_419 : gapC PR484 1150 1011 U484 419 421 = true := (and_t.mp ee1062).1
theorem r235_0 : rightsC 71 360 PR235 1150 1134 U235 111 2453 3084 [([], 4294967295)] = true := (and_t.mp ee1062).2
theorem g455_0 : gapC PR455 1150 1106 U455 0 378 = true := by decide +kernel
theorem g205_470 : gapC PR205 1150 1147 U205 470 300 = true := by decide +kernel
end N7

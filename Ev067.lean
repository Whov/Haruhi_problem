import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1172 : and (deadC 71 360 p724 U724 69 4727) (and (deadC 71 360 p725 U725 69 4727) (and (deadC 71 360 p646 U646 19 3959) (and (deadC 71 360 p741 U741 188 3809) (and (deadC 71 360 p959 U959 22 4247) (and (deadC 71 360 p995 U995 22 4247) (and (deadC 71 360 p757 U757 6 581) (and (deadC 71 360 p642 U642 4 4082) (and (deadC 71 360 p897 U897 55 158) (and (deadC 71 360 p919 U919 238 4766) (and (deadC 71 360 p941 U941 55 158) (deadC 71 360 p977 U977 55 158))))))))))) = true := by decide +kernel
theorem s724 : deadC 71 360 p724 U724 69 4727 = true := (and_t.mp ee1172).1
theorem s725 : deadC 71 360 p725 U725 69 4727 = true := (and_t.mp (and_t.mp ee1172).2).1
theorem s646 : deadC 71 360 p646 U646 19 3959 = true := (and_t.mp (and_t.mp (and_t.mp ee1172).2).2).1
theorem s741 : deadC 71 360 p741 U741 188 3809 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1172).2).2).2).1
theorem s959 : deadC 71 360 p959 U959 22 4247 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1172).2).2).2).2).1
theorem s995 : deadC 71 360 p995 U995 22 4247 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1172).2).2).2).2).2).1
theorem s757 : deadC 71 360 p757 U757 6 581 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1172).2).2).2).2).2).2).1
theorem s642 : deadC 71 360 p642 U642 4 4082 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1172).2).2).2).2).2).2).2).1
theorem s897 : deadC 71 360 p897 U897 55 158 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1172).2).2).2).2).2).2).2).2).1
theorem s919 : deadC 71 360 p919 U919 238 4766 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1172).2).2).2).2).2).2).2).2).2).1
theorem s941 : deadC 71 360 p941 U941 55 158 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1172).2).2).2).2).2).2).2).2).2).2).1
theorem s977 : deadC 71 360 p977 U977 55 158 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1172).2).2).2).2).2).2).2).2).2).2).2
theorem ee658 : and (gapC PR215 1066 1065 U215 290 10) (gapC PR176 1150 1074 U176 656 184) = true := by decide +kernel
theorem g215_290 : gapC PR215 1066 1065 U215 290 10 = true := (and_t.mp ee658).1
theorem g176_656 : gapC PR176 1150 1074 U176 656 184 = true := (and_t.mp ee658).2
theorem ee540 : and (gapC PR183 1066 1033 U183 0 840) (rightsC 71 360 PR385 1150 1148 U385 140 1836 326 [([], 4294967295)]) = true := by decide +kernel
theorem g183_0 : gapC PR183 1066 1033 U183 0 840 = true := (and_t.mp ee540).1
theorem r385_0 : rightsC 71 360 PR385 1150 1148 U385 140 1836 326 [([], 4294967295)] = true := (and_t.mp ee540).2
theorem g235_362 : gapC PR235 1150 1134 U235 362 444 = true := by decide +kernel
theorem g436_168 : gapC PR436 1150 1149 U436 168 132 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1148 : and (deadC 71 360 p773 U773 64 4607) (and (deadC 71 360 p796 U796 64 4607) (and (deadC 71 360 p613 U613 6 1922) (and (deadC 71 360 p765 U765 19 1053) (and (deadC 71 360 p744 U744 253 3672) (and (deadC 71 360 p745 U745 19 881) (and (deadC 71 360 p876 U876 14 1989) (and (deadC 71 360 p920 U920 14 1989) (and (deadC 71 360 p956 U956 14 1989) (and (deadC 71 360 p992 U992 14 1989) (and (deadC 71 360 p884 U884 217 656) (deadC 71 360 p928 U928 217 656))))))))))) = true := by decide +kernel
theorem s773 : deadC 71 360 p773 U773 64 4607 = true := (and_t.mp ee1148).1
theorem s796 : deadC 71 360 p796 U796 64 4607 = true := (and_t.mp (and_t.mp ee1148).2).1
theorem s613 : deadC 71 360 p613 U613 6 1922 = true := (and_t.mp (and_t.mp (and_t.mp ee1148).2).2).1
theorem s765 : deadC 71 360 p765 U765 19 1053 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1148).2).2).2).1
theorem s744 : deadC 71 360 p744 U744 253 3672 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1148).2).2).2).2).1
theorem s745 : deadC 71 360 p745 U745 19 881 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1148).2).2).2).2).2).1
theorem s876 : deadC 71 360 p876 U876 14 1989 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1148).2).2).2).2).2).2).1
theorem s920 : deadC 71 360 p920 U920 14 1989 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1148).2).2).2).2).2).2).2).1
theorem s956 : deadC 71 360 p956 U956 14 1989 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1148).2).2).2).2).2).2).2).2).1
theorem s992 : deadC 71 360 p992 U992 14 1989 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1148).2).2).2).2).2).2).2).2).2).1
theorem s884 : deadC 71 360 p884 U884 217 656 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1148).2).2).2).2).2).2).2).2).2).2).1
theorem s928 : deadC 71 360 p928 U928 217 656 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1148).2).2).2).2).2).2).2).2).2).2).2
theorem ee489 : and (gapC PR217 1150 1149 U217 446 108) (leftC 71 PR547 1150 1008 U547 1008 [] 2147483647) = true := by decide +kernel
theorem g217_446 : gapC PR217 1150 1149 U217 446 108 = true := (and_t.mp ee489).1
theorem l547_0 : leftC 71 PR547 1150 1008 U547 1008 [] 2147483647 = true := (and_t.mp ee489).2
theorem ee832 : and (rightsC 71 360 PR611 1150 1149 U611 182 1049 3974 [([], 3623877631)]) (gapC PR135 1150 1149 U135 790 50) = true := by decide +kernel
theorem r611_1 : rightsC 71 360 PR611 1150 1149 U611 182 1049 3974 [([], 3623877631)] = true := (and_t.mp ee832).1
theorem g135_790 : gapC PR135 1150 1149 U135 790 50 = true := (and_t.mp ee832).2
theorem g465_314 : gapC PR465 1150 1043 U465 314 481 = true := by decide +kernel
theorem g365_290 : gapC PR365 1150 1096 U365 290 144 = true := by decide +kernel
end N7

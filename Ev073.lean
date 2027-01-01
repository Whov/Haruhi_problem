import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1178 : and (deadC 71 360 p1043 U1043 54 2821) (and (deadC 71 360 p1045 U1045 33 2430) (and (deadC 71 360 p894 U894 147 2102) (and (deadC 71 360 p938 U938 147 2102) (and (deadC 71 360 p974 U974 147 2102) (and (deadC 71 360 p1010 U1010 147 2102) (and (deadC 71 360 p733 U733 38 2781) (and (deadC 71 360 p990 U990 164 1137) (and (deadC 71 360 p1026 U1026 164 1137) (and (deadC 71 360 p702 U702 15 120) (and (deadC 71 360 p720 U720 15 120) (deadC 71 360 p747 U747 61 4364))))))))))) = true := by decide +kernel
theorem s1043 : deadC 71 360 p1043 U1043 54 2821 = true := (and_t.mp ee1178).1
theorem s1045 : deadC 71 360 p1045 U1045 33 2430 = true := (and_t.mp (and_t.mp ee1178).2).1
theorem s894 : deadC 71 360 p894 U894 147 2102 = true := (and_t.mp (and_t.mp (and_t.mp ee1178).2).2).1
theorem s938 : deadC 71 360 p938 U938 147 2102 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1178).2).2).2).1
theorem s974 : deadC 71 360 p974 U974 147 2102 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1178).2).2).2).2).1
theorem s1010 : deadC 71 360 p1010 U1010 147 2102 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1178).2).2).2).2).2).1
theorem s733 : deadC 71 360 p733 U733 38 2781 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1178).2).2).2).2).2).2).1
theorem s990 : deadC 71 360 p990 U990 164 1137 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1178).2).2).2).2).2).2).2).1
theorem s1026 : deadC 71 360 p1026 U1026 164 1137 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1178).2).2).2).2).2).2).2).2).1
theorem s702 : deadC 71 360 p702 U702 15 120 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1178).2).2).2).2).2).2).2).2).2).1
theorem s720 : deadC 71 360 p720 U720 15 120 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1178).2).2).2).2).2).2).2).2).2).2).1
theorem s747 : deadC 71 360 p747 U747 61 4364 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1178).2).2).2).2).2).2).2).2).2).2).2
theorem ee498 : and (gapC PR75 1150 1149 U75 154 142) (leftC 71 PR521 1150 1068 U521 1068 [] 2147483647) = true := by decide +kernel
theorem g75_154 : gapC PR75 1150 1149 U75 154 142 = true := (and_t.mp ee498).1
theorem l521_0 : leftC 71 PR521 1150 1068 U521 1068 [] 2147483647 = true := (and_t.mp ee498).2
theorem ee701 : and (gapC PR215 1066 1065 U215 300 14) (leftC 71 PR211 1090 1082 U211 1082 [] 2147483647) = true := by decide +kernel
theorem g215_300 : gapC PR215 1066 1065 U215 300 14 = true := (and_t.mp ee701).1
theorem l211_0 : leftC 71 PR211 1090 1082 U211 1082 [] 2147483647 = true := (and_t.mp ee701).2
theorem g499_0 : gapC PR499 1150 1020 U499 0 581 = true := by decide +kernel
theorem g222_413 : gapC PR222 1150 1122 U222 413 73 = true := by decide +kernel
end N7

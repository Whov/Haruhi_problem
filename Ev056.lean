import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1161 : and (deadC 71 360 p1075 U1075 35 447) (and (deadC 71 360 p855 U855 181 2974) (and (deadC 71 360 p786 U786 1 4557) (and (deadC 71 360 p809 U809 1 4557) (and (deadC 71 360 p1058 U1058 101 4811) (and (deadC 71 360 p1081 U1081 101 4811) (and (deadC 71 360 p991 U991 190 1763) (and (deadC 71 360 p1027 U1027 190 1763) (and (deadC 71 360 p911 U911 190 1763) (and (deadC 71 360 p955 U955 190 1763) (and (deadC 71 360 p700 U700 36 126) (deadC 71 360 p718 U718 36 126))))))))))) = true := by decide +kernel
theorem s1075 : deadC 71 360 p1075 U1075 35 447 = true := (and_t.mp ee1161).1
theorem s855 : deadC 71 360 p855 U855 181 2974 = true := (and_t.mp (and_t.mp ee1161).2).1
theorem s786 : deadC 71 360 p786 U786 1 4557 = true := (and_t.mp (and_t.mp (and_t.mp ee1161).2).2).1
theorem s809 : deadC 71 360 p809 U809 1 4557 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1161).2).2).2).1
theorem s1058 : deadC 71 360 p1058 U1058 101 4811 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1161).2).2).2).2).1
theorem s1081 : deadC 71 360 p1081 U1081 101 4811 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1161).2).2).2).2).2).1
theorem s991 : deadC 71 360 p991 U991 190 1763 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1161).2).2).2).2).2).2).1
theorem s1027 : deadC 71 360 p1027 U1027 190 1763 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1161).2).2).2).2).2).2).2).1
theorem s911 : deadC 71 360 p911 U911 190 1763 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1161).2).2).2).2).2).2).2).2).1
theorem s955 : deadC 71 360 p955 U955 190 1763 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1161).2).2).2).2).2).2).2).2).2).1
theorem s700 : deadC 71 360 p700 U700 36 126 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1161).2).2).2).2).2).2).2).2).2).2).1
theorem s718 : deadC 71 360 p718 U718 36 126 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1161).2).2).2).2).2).2).2).2).2).2).2
theorem ee703 : and (gapC PR135 1150 1149 U135 0 80) (smallC 136 71 360 1 true p60 [([], 4294967295)] PR60 1066 928 0 U60 230 3997 108093 1568) = true := by decide +kernel
theorem g135_0 : gapC PR135 1150 1149 U135 0 80 = true := (and_t.mp ee703).1
theorem s60 : smallC 136 71 360 1 true p60 [([], 4294967295)] PR60 1066 928 0 U60 230 3997 108093 1568 = true := (and_t.mp ee703).2
theorem ee1053 : and (smallC 136 71 360 1 true p554 [([], 4294967295)] PR554 1150 974 0 U554 190 965 132643 2882) (leftC 71 PR467 1150 1149 U467 1149 [] 2147483647) = true := by decide +kernel
theorem s554 : smallC 136 71 360 1 true p554 [([], 4294967295)] PR554 1150 974 0 U554 190 965 132643 2882 = true := (and_t.mp ee1053).1
theorem l467_0 : leftC 71 PR467 1150 1149 U467 1149 [] 2147483647 = true := (and_t.mp ee1053).2
theorem g38_170 : gapC PR38 1150 1112 U38 170 149 = true := by decide +kernel
theorem g172_0 : gapC PR172 1150 1011 U172 0 840 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1167 : and (deadC 71 360 p871 U871 17 2998) (and (deadC 71 360 p892 U892 147 4622) (and (deadC 71 360 p936 U936 147 4622) (and (deadC 71 360 p972 U972 147 4622) (and (deadC 71 360 p1008 U1008 147 4622) (and (deadC 71 360 p698 U698 178 1386) (and (deadC 71 360 p716 U716 178 1386) (and (deadC 71 360 p637 U637 80 1179) (and (deadC 71 360 p864 U864 38 2924) (and (deadC 71 360 p1065 U1065 133 1529) (and (deadC 71 360 p1088 U1088 133 1529) (deadC 71 360 p663 U663 235 3125))))))))))) = true := by decide +kernel
theorem s871 : deadC 71 360 p871 U871 17 2998 = true := (and_t.mp ee1167).1
theorem s892 : deadC 71 360 p892 U892 147 4622 = true := (and_t.mp (and_t.mp ee1167).2).1
theorem s936 : deadC 71 360 p936 U936 147 4622 = true := (and_t.mp (and_t.mp (and_t.mp ee1167).2).2).1
theorem s972 : deadC 71 360 p972 U972 147 4622 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1167).2).2).2).1
theorem s1008 : deadC 71 360 p1008 U1008 147 4622 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1167).2).2).2).2).1
theorem s698 : deadC 71 360 p698 U698 178 1386 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1167).2).2).2).2).2).1
theorem s716 : deadC 71 360 p716 U716 178 1386 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1167).2).2).2).2).2).2).1
theorem s637 : deadC 71 360 p637 U637 80 1179 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1167).2).2).2).2).2).2).2).1
theorem s864 : deadC 71 360 p864 U864 38 2924 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1167).2).2).2).2).2).2).2).2).1
theorem s1065 : deadC 71 360 p1065 U1065 133 1529 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1167).2).2).2).2).2).2).2).2).2).1
theorem s1088 : deadC 71 360 p1088 U1088 133 1529 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1167).2).2).2).2).2).2).2).2).2).2).1
theorem s663 : deadC 71 360 p663 U663 235 3125 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1167).2).2).2).2).2).2).2).2).2).2).2
theorem ee1096 : and (rightsC 71 360 PR78 1150 1147 U78 182 5017 3770 [([27, 29, 29], 3758096383)]) (rightsC 71 360 PR310 1150 1126 U310 161 2072 900 [([], 4294967295)]) = true := by decide +kernel
theorem r78_1 : rightsC 71 360 PR78 1150 1147 U78 182 5017 3770 [([27, 29, 29], 3758096383)] = true := (and_t.mp ee1096).1
theorem r310_0 : rightsC 71 360 PR310 1150 1126 U310 161 2072 900 [([], 4294967295)] = true := (and_t.mp ee1096).2
theorem ee1021 : and (rightsC 71 360 PR465 1150 1043 U465 111 2371 1110 [([], 4294967295)]) (smallC 136 71 360 1 true p312 [([], 4294967295)] PR312 1150 1023 0 U312 140 3434 131393 5331) = true := by decide +kernel
theorem r465_0 : rightsC 71 360 PR465 1150 1043 U465 111 2371 1110 [([], 4294967295)] = true := (and_t.mp ee1021).1
theorem s312 : smallC 136 71 360 1 true p312 [([], 4294967295)] PR312 1150 1023 0 U312 140 3434 131393 5331 = true := (and_t.mp ee1021).2
theorem g393_403 : gapC PR393 1150 1090 U393 403 211 = true := by decide +kernel
theorem g230_0 : gapC PR230 1150 1085 U230 0 384 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1159 : and (deadC 71 360 p772 U772 85 4667) (and (deadC 71 360 p795 U795 85 4667) (and (deadC 71 360 p756 U756 9 2070) (and (deadC 71 360 p776 U776 114 807) (and (deadC 71 360 p799 U799 114 807) (and (deadC 71 360 p737 U737 99 3881) (and (deadC 71 360 p838 U838 77 524) (and (deadC 71 360 p878 U878 114 4503) (and (deadC 71 360 p922 U922 114 4503) (and (deadC 71 360 p1040 U1040 62 1823) (and (deadC 71 360 p1047 U1047 62 1823) (deadC 71 360 p908 U908 217 4289))))))))))) = true := by decide +kernel
theorem s772 : deadC 71 360 p772 U772 85 4667 = true := (and_t.mp ee1159).1
theorem s795 : deadC 71 360 p795 U795 85 4667 = true := (and_t.mp (and_t.mp ee1159).2).1
theorem s756 : deadC 71 360 p756 U756 9 2070 = true := (and_t.mp (and_t.mp (and_t.mp ee1159).2).2).1
theorem s776 : deadC 71 360 p776 U776 114 807 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1159).2).2).2).1
theorem s799 : deadC 71 360 p799 U799 114 807 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1159).2).2).2).2).1
theorem s737 : deadC 71 360 p737 U737 99 3881 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1159).2).2).2).2).2).1
theorem s838 : deadC 71 360 p838 U838 77 524 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1159).2).2).2).2).2).2).1
theorem s878 : deadC 71 360 p878 U878 114 4503 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1159).2).2).2).2).2).2).2).1
theorem s922 : deadC 71 360 p922 U922 114 4503 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1159).2).2).2).2).2).2).2).2).1
theorem s1040 : deadC 71 360 p1040 U1040 62 1823 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1159).2).2).2).2).2).2).2).2).2).1
theorem s1047 : deadC 71 360 p1047 U1047 62 1823 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1159).2).2).2).2).2).2).2).2).2).2).1
theorem s908 : deadC 71 360 p908 U908 217 4289 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1159).2).2).2).2).2).2).2).2).2).2).2
theorem ee679 : and (gapC PR215 1066 1065 U215 270 18) (smallC 136 71 360 1 true p505 [([], 4294967295)] PR505 1150 805 0 U505 222 4387 116550 5006) = true := by decide +kernel
theorem g215_270 : gapC PR215 1066 1065 U215 270 18 = true := (and_t.mp ee679).1
theorem s505 : smallC 136 71 360 1 true p505 [([], 4294967295)] PR505 1150 805 0 U505 222 4387 116550 5006 = true := (and_t.mp ee679).2
theorem ee705 : and (gapC PR352 1150 1149 U352 170 124) (leftC 71 PR325 1150 1096 U325 1095 [] 2147483647) = true := by decide +kernel
theorem g352_170 : gapC PR352 1150 1149 U352 170 124 = true := (and_t.mp ee705).1
theorem l325_0 : leftC 71 PR325 1150 1096 U325 1095 [] 2147483647 = true := (and_t.mp ee705).2
theorem g274_0 : gapC PR274 1150 1115 U274 0 325 = true := by decide +kernel
theorem g94_0 : gapC PR94 1150 1148 U94 0 318 = true := by decide +kernel
end N7

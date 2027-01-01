import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1162 : and (deadC 71 360 p693 U693 20 1214) (and (deadC 71 360 p711 U711 20 1214) (and (deadC 71 360 p863 U863 109 1542) (and (deadC 71 360 p660 U660 165 931) (and (deadC 71 360 p916 U916 181 2984) (and (deadC 71 360 p1069 U1069 91 1817) (and (deadC 71 360 p1092 U1092 91 1817) (and (deadC 71 360 p622 U622 146 2959) (and (deadC 71 360 p624 U624 111 1584) (and (deadC 71 360 p843 U843 177 3175) (and (deadC 71 360 p692 U692 183 4375) (deadC 71 360 p710 U710 183 4375))))))))))) = true := by decide +kernel
theorem s693 : deadC 71 360 p693 U693 20 1214 = true := (and_t.mp ee1162).1
theorem s711 : deadC 71 360 p711 U711 20 1214 = true := (and_t.mp (and_t.mp ee1162).2).1
theorem s863 : deadC 71 360 p863 U863 109 1542 = true := (and_t.mp (and_t.mp (and_t.mp ee1162).2).2).1
theorem s660 : deadC 71 360 p660 U660 165 931 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1162).2).2).2).1
theorem s916 : deadC 71 360 p916 U916 181 2984 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1162).2).2).2).2).1
theorem s1069 : deadC 71 360 p1069 U1069 91 1817 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1162).2).2).2).2).2).1
theorem s1092 : deadC 71 360 p1092 U1092 91 1817 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1162).2).2).2).2).2).2).1
theorem s622 : deadC 71 360 p622 U622 146 2959 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1162).2).2).2).2).2).2).2).1
theorem s624 : deadC 71 360 p624 U624 111 1584 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1162).2).2).2).2).2).2).2).2).1
theorem s843 : deadC 71 360 p843 U843 177 3175 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1162).2).2).2).2).2).2).2).2).2).1
theorem s692 : deadC 71 360 p692 U692 183 4375 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1162).2).2).2).2).2).2).2).2).2).2).1
theorem s710 : deadC 71 360 p710 U710 183 4375 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1162).2).2).2).2).2).2).2).2).2).2).2
theorem ee730 : and (smallC 136 71 360 1 true p322 [([], 4294967295)] PR322 1150 1023 1 U322 119 86 133285 2290) (smallC 136 71 360 1 true p35 [([], 4294967295)] PR35 1150 908 0 U35 172 14 118549 4260) = true := by decide +kernel
theorem s322 : smallC 136 71 360 1 true p322 [([], 4294967295)] PR322 1150 1023 1 U322 119 86 133285 2290 = true := (and_t.mp ee730).1
theorem s35 : smallC 136 71 360 1 true p35 [([], 4294967295)] PR35 1150 908 0 U35 172 14 118549 4260 = true := (and_t.mp ee730).2
theorem ee654 : and (gapC PR570 1150 1149 U570 355 43) (leftC 71 PR549 1150 1037 U549 1037 [] 2147483647) = true := by decide +kernel
theorem g570_355 : gapC PR570 1150 1149 U570 355 43 = true := (and_t.mp ee654).1
theorem l549_0 : leftC 71 PR549 1150 1037 U549 1037 [] 2147483647 = true := (and_t.mp ee654).2
theorem g241_0 : gapC PR241 970 950 U241 0 326 = true := by decide +kernel
theorem g399_0 : gapC PR399 1150 1148 U399 0 296 = true := by decide +kernel
end N7

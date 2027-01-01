import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1184 : and (deadC 71 360 p625 U625 11 100) (and (deadC 71 360 p626 U626 11 100) (and (deadC 71 360 p628 U628 43 2770) (and (deadC 71 360 p656 U656 28 1949) (and (deadC 71 360 p783 U783 93 1239) (and (deadC 71 360 p806 U806 93 1239) (and (deadC 71 360 p842 U842 106 4862) (and (deadC 71 360 p845 U845 106 4982) (and (deadC 71 360 p1037 U1037 104 890) (and (deadC 71 360 p1044 U1044 104 890) (and (deadC 71 360 p653 U653 1 1316) (deadC 71 360 p694 U694 49 3656))))))))))) = true := by decide +kernel
theorem s625 : deadC 71 360 p625 U625 11 100 = true := (and_t.mp ee1184).1
theorem s626 : deadC 71 360 p626 U626 11 100 = true := (and_t.mp (and_t.mp ee1184).2).1
theorem s628 : deadC 71 360 p628 U628 43 2770 = true := (and_t.mp (and_t.mp (and_t.mp ee1184).2).2).1
theorem s656 : deadC 71 360 p656 U656 28 1949 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1184).2).2).2).1
theorem s783 : deadC 71 360 p783 U783 93 1239 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1184).2).2).2).2).1
theorem s806 : deadC 71 360 p806 U806 93 1239 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1184).2).2).2).2).2).1
theorem s842 : deadC 71 360 p842 U842 106 4862 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1184).2).2).2).2).2).2).1
theorem s845 : deadC 71 360 p845 U845 106 4982 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1184).2).2).2).2).2).2).2).1
theorem s1037 : deadC 71 360 p1037 U1037 104 890 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1184).2).2).2).2).2).2).2).2).1
theorem s1044 : deadC 71 360 p1044 U1044 104 890 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1184).2).2).2).2).2).2).2).2).2).1
theorem s653 : deadC 71 360 p653 U653 1 1316 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1184).2).2).2).2).2).2).2).2).2).2).1
theorem s694 : deadC 71 360 p694 U694 49 3656 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1184).2).2).2).2).2).2).2).2).2).2).2
theorem ee539 : and (gapC PR467 1150 1149 U467 194 82) (leftC 71 PR311 1150 1114 U311 1114 [] 2147483647) = true := by decide +kernel
theorem g467_194 : gapC PR467 1150 1149 U467 194 82 = true := (and_t.mp ee539).1
theorem l311_0 : leftC 71 PR311 1150 1114 U311 1114 [] 2147483647 = true := (and_t.mp ee539).2
theorem ee1040 : and (smallC 136 71 360 1 true p320 [([], 4294967295)] PR320 1150 1120 0 U320 198 3056 130287 1934) (rightsC 71 360 PR94 1150 1148 U94 111 2138 1614 [([], 4294967295)]) = true := by decide +kernel
theorem s320 : smallC 136 71 360 1 true p320 [([], 4294967295)] PR320 1150 1120 0 U320 198 3056 130287 1934 = true := (and_t.mp ee1040).1
theorem r94_0 : rightsC 71 360 PR94 1150 1148 U94 111 2138 1614 [([], 4294967295)] = true := (and_t.mp ee1040).2
theorem g61_198 : gapC PR61 1150 1148 U61 198 71 = true := by decide +kernel
theorem g135_494 : gapC PR135 1150 1149 U135 494 101 = true := by decide +kernel
end N7

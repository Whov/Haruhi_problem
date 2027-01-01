import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1155 : and (deadC 71 360 p774 U774 114 87) (and (deadC 71 360 p778 U778 43 4487) (and (deadC 71 360 p797 U797 114 87) (and (deadC 71 360 p801 U801 43 4487) (and (deadC 71 360 p753 U753 172 3733) (and (deadC 71 360 p1034 U1034 114 3030) (and (deadC 71 360 p777 U777 185 568) (and (deadC 71 360 p800 U800 185 568) (and (deadC 71 360 p982 U982 186 4617) (and (deadC 71 360 p1018 U1018 186 4617) (and (deadC 71 360 p1073 U1073 201 1888) (deadC 71 360 p1096 U1096 201 1888))))))))))) = true := by decide +kernel
theorem s774 : deadC 71 360 p774 U774 114 87 = true := (and_t.mp ee1155).1
theorem s778 : deadC 71 360 p778 U778 43 4487 = true := (and_t.mp (and_t.mp ee1155).2).1
theorem s797 : deadC 71 360 p797 U797 114 87 = true := (and_t.mp (and_t.mp (and_t.mp ee1155).2).2).1
theorem s801 : deadC 71 360 p801 U801 43 4487 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1155).2).2).2).1
theorem s753 : deadC 71 360 p753 U753 172 3733 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1155).2).2).2).2).1
theorem s1034 : deadC 71 360 p1034 U1034 114 3030 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1155).2).2).2).2).2).1
theorem s777 : deadC 71 360 p777 U777 185 568 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1155).2).2).2).2).2).2).1
theorem s800 : deadC 71 360 p800 U800 185 568 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1155).2).2).2).2).2).2).2).1
theorem s982 : deadC 71 360 p982 U982 186 4617 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1155).2).2).2).2).2).2).2).2).1
theorem s1018 : deadC 71 360 p1018 U1018 186 4617 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1155).2).2).2).2).2).2).2).2).2).1
theorem s1073 : deadC 71 360 p1073 U1073 201 1888 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1155).2).2).2).2).2).2).2).2).2).2).1
theorem s1096 : deadC 71 360 p1096 U1096 201 1888 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1155).2).2).2).2).2).2).2).2).2).2).2
theorem ee1088 : and (rightsC 71 360 PR211 1090 1082 U211 161 1791 1470 [([], 3758096383)]) (rightsC 71 360 PR39 1150 1058 U39 111 2059 3806 [([], 4294967295)]) = true := by decide +kernel
theorem r211_1 : rightsC 71 360 PR211 1090 1082 U211 161 1791 1470 [([], 3758096383)] = true := (and_t.mp ee1088).1
theorem r39_0 : rightsC 71 360 PR39 1150 1058 U39 111 2059 3806 [([], 4294967295)] = true := (and_t.mp ee1088).2
theorem ee828 : and (rightsC 71 360 PR599 1150 1144 U599 111 2316 1638 [([], 4294967295)]) (smallC 136 71 360 1 true p606 [([], 4294967295)] PR606 1150 798 0 U606 177 2680 126660 4089) = true := by decide +kernel
theorem r599_0 : rightsC 71 360 PR599 1150 1144 U599 111 2316 1638 [([], 4294967295)] = true := (and_t.mp ee828).1
theorem s606 : smallC 136 71 360 1 true p606 [([], 4294967295)] PR606 1150 798 0 U606 177 2680 126660 4089 = true := (and_t.mp ee828).2
theorem g241_326 : gapC PR241 970 950 U241 326 386 = true := by decide +kernel
theorem g460_0 : gapC PR460 1066 1026 U460 0 390 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1185 : and (deadC 71 360 p712 U712 49 3656) (and (deadC 71 360 p846 U846 14 680) (and (deadC 71 360 p853 U853 23 688) (and (deadC 71 360 p912 U912 27 4860) (and (deadC 71 360 p1035 U1035 11 3624) (and (deadC 71 360 p655 U655 49 1637) (and (deadC 71 360 p1070 U1070 191 4215) (and (deadC 71 360 p1093 U1093 191 4215) (and (deadC 71 360 p690 U690 6 502) (and (deadC 71 360 p708 U708 6 502) (and (deadC 71 360 p1039 U1039 104 2117) (deadC 71 360 p1046 U1046 104 2117))))))))))) = true := by decide +kernel
theorem s712 : deadC 71 360 p712 U712 49 3656 = true := (and_t.mp ee1185).1
theorem s846 : deadC 71 360 p846 U846 14 680 = true := (and_t.mp (and_t.mp ee1185).2).1
theorem s853 : deadC 71 360 p853 U853 23 688 = true := (and_t.mp (and_t.mp (and_t.mp ee1185).2).2).1
theorem s912 : deadC 71 360 p912 U912 27 4860 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1185).2).2).2).1
theorem s1035 : deadC 71 360 p1035 U1035 11 3624 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1185).2).2).2).2).1
theorem s655 : deadC 71 360 p655 U655 49 1637 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1185).2).2).2).2).2).1
theorem s1070 : deadC 71 360 p1070 U1070 191 4215 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1185).2).2).2).2).2).2).1
theorem s1093 : deadC 71 360 p1093 U1093 191 4215 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1185).2).2).2).2).2).2).2).1
theorem s690 : deadC 71 360 p690 U690 6 502 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1185).2).2).2).2).2).2).2).2).1
theorem s708 : deadC 71 360 p708 U708 6 502 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1185).2).2).2).2).2).2).2).2).2).1
theorem s1039 : deadC 71 360 p1039 U1039 104 2117 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1185).2).2).2).2).2).2).2).2).2).2).1
theorem s1046 : deadC 71 360 p1046 U1046 104 2117 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1185).2).2).2).2).2).2).2).2).2).2).2
theorem ee543 : and (gapC PR612 1150 1224 U612 7 7) (leftC 71 PR431 1150 1070 U431 1070 [] 2147483647) = true := by decide +kernel
theorem g612_7 : gapC PR612 1150 1224 U612 7 7 = true := (and_t.mp ee543).1
theorem l431_0 : leftC 71 PR431 1150 1070 U431 1070 [] 2147483647 = true := (and_t.mp ee543).2
theorem ee978 : and (rightsC 71 360 PR523 1150 1087 U523 161 2123 1262 [([], 4294967295)]) (gapC PR471 1150 1041 U471 494 346) = true := by decide +kernel
theorem r523_0 : rightsC 71 360 PR523 1150 1087 U523 161 2123 1262 [([], 4294967295)] = true := (and_t.mp ee978).1
theorem g471_494 : gapC PR471 1150 1041 U471 494 346 = true := (and_t.mp ee978).2
theorem g69_368 : gapC PR69 1090 986 U69 368 446 = true := by decide +kernel
theorem g612_566 : gapC PR612 1150 1224 U612 566 33 = true := by decide +kernel
end N7

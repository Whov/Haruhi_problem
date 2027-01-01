import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1182 : and (deadC 71 360 p1089 U1089 41 2409) (and (deadC 71 360 p631 U631 103 1118) (and (deadC 71 360 p960 U960 1 4223) (and (deadC 71 360 p996 U996 1 4223) (and (deadC 71 360 p746 U746 11 823) (and (deadC 71 360 p770 U770 35 882) (and (deadC 71 360 p874 U874 19 3094) (and (deadC 71 360 p875 U875 19 3094) (and (deadC 71 360 p632 U632 11 100) (and (deadC 71 360 p657 U657 36 3714) (and (deadC 71 360 p794 U794 69 512) (deadC 71 360 p817 U817 69 512))))))))))) = true := by decide +kernel
theorem s1089 : deadC 71 360 p1089 U1089 41 2409 = true := (and_t.mp ee1182).1
theorem s631 : deadC 71 360 p631 U631 103 1118 = true := (and_t.mp (and_t.mp ee1182).2).1
theorem s960 : deadC 71 360 p960 U960 1 4223 = true := (and_t.mp (and_t.mp (and_t.mp ee1182).2).2).1
theorem s996 : deadC 71 360 p996 U996 1 4223 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1182).2).2).2).1
theorem s746 : deadC 71 360 p746 U746 11 823 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1182).2).2).2).2).1
theorem s770 : deadC 71 360 p770 U770 35 882 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1182).2).2).2).2).2).1
theorem s874 : deadC 71 360 p874 U874 19 3094 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1182).2).2).2).2).2).2).1
theorem s875 : deadC 71 360 p875 U875 19 3094 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1182).2).2).2).2).2).2).2).1
theorem s632 : deadC 71 360 p632 U632 11 100 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1182).2).2).2).2).2).2).2).2).1
theorem s657 : deadC 71 360 p657 U657 36 3714 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1182).2).2).2).2).2).2).2).2).2).1
theorem s794 : deadC 71 360 p794 U794 69 512 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1182).2).2).2).2).2).2).2).2).2).2).1
theorem s817 : deadC 71 360 p817 U817 69 512 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1182).2).2).2).2).2).2).2).2).2).2).2
theorem ee987 : and (rightsC 71 360 PR300 1150 1143 U300 111 2412 1638 [([29, 29, 27], 4294967295)]) (gapC PR287 1150 1139 U287 528 312) = true := by decide +kernel
theorem r300_1 : rightsC 71 360 PR300 1150 1143 U300 111 2412 1638 [([29, 29, 27], 4294967295)] = true := (and_t.mp ee987).1
theorem g287_528 : gapC PR287 1150 1139 U287 528 312 = true := (and_t.mp ee987).2
theorem ee911 : and (rightsC 71 360 PR318 1150 1129 U318 253 1816 3386 [([], 4227858431)]) (smallC 136 71 360 1 true p355 [([], 4294967295)] PR355 1150 862 0 U355 164 3174 124166 2047) = true := by decide +kernel
theorem r318_1 : rightsC 71 360 PR318 1150 1129 U318 253 1816 3386 [([], 4227858431)] = true := (and_t.mp ee911).1
theorem s355 : smallC 136 71 360 1 true p355 [([], 4294967295)] PR355 1150 862 0 U355 164 3174 124166 2047 = true := (and_t.mp ee911).2
theorem g229_438 : gapC PR229 1150 1082 U229 438 280 = true := by decide +kernel
theorem g303_241 : gapC PR303 1150 1149 U303 241 31 = true := by decide +kernel
end N7

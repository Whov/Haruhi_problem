import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee467 : and (gapC PR303 1150 1149 U303 272 52) (smallC 136 71 360 1 true p41 [([], 4294967295)] PR41 1150 810 0 U41 368 3632 78312 699) = true := by decide +kernel
theorem g303_272 : gapC PR303 1150 1149 U303 272 52 = true := (and_t.mp ee467).1
theorem s41 : smallC 136 71 360 1 true p41 [([], 4294967295)] PR41 1150 810 0 U41 368 3632 78312 699 = true := (and_t.mp ee467).2
theorem ee887 : and (gapP PR612 1150 1224 U612 78 1 [] 2147483647) (rightsC 71 360 PR66 1150 1068 U66 111 2059 3084 [([], 4294967295)]) = true := by decide +kernel
theorem g612_78_1_0 : gapP PR612 1150 1224 U612 78 1 [] 2147483647 = true := (and_t.mp ee887).1
theorem r66_0 : rightsC 71 360 PR66 1150 1068 U66 111 2059 3084 [([], 4294967295)] = true := (and_t.mp ee887).2
theorem ee610 : and (smallC 136 71 360 1 true p377 [([], 4294967295)] PR377 1150 1014 0 U377 190 1278 133110 2455) (gapC PR34 1150 1147 U34 804 36) = true := by decide +kernel
theorem s377 : smallC 136 71 360 1 true p377 [([], 4294967295)] PR377 1150 1014 0 U377 190 1278 133110 2455 = true := (and_t.mp ee610).1
theorem g34_804 : gapC PR34 1150 1147 U34 804 36 = true := (and_t.mp ee610).2
theorem ee905 : and (gapC PR215 1066 1065 U215 24 26) (rightsC 71 360 PR270 1150 1059 U270 119 2288 518 [([], 4294967295)]) = true := by decide +kernel
theorem g215_24 : gapC PR215 1066 1065 U215 24 26 = true := (and_t.mp ee905).1
theorem r270_0 : rightsC 71 360 PR270 1150 1059 U270 119 2288 518 [([], 4294967295)] = true := (and_t.mp ee905).2
theorem g373_80 : gapC PR373 1150 1149 U373 80 104 = true := by decide +kernel
end N7

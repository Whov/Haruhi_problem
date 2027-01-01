import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee396 : and (rightsC 71 360 PR468 1150 1097 U468 111 1561 3902 [([29, 29], 3758096383), ([], 3615490015), ([29], 3758096383)]) (leftC 71 PR249 1150 1001 U249 1001 [] 2147483647) = true := by decide +kernel
theorem r468_1 : rightsC 71 360 PR468 1150 1097 U468 111 1561 3902 [([29, 29], 3758096383), ([], 3615490015), ([29], 3758096383)] = true := (and_t.mp ee396).1
theorem l249_0 : leftC 71 PR249 1150 1001 U249 1001 [] 2147483647 = true := (and_t.mp ee396).2
theorem ee740 : and (gapC PR25 1150 1016 U25 0 840) (gapC PR117 1150 1045 U117 664 176) = true := by decide +kernel
theorem g25_0 : gapC PR25 1150 1016 U25 0 840 = true := (and_t.mp ee740).1
theorem g117_664 : gapC PR117 1150 1045 U117 664 176 = true := (and_t.mp ee740).2
theorem ee1026 : and (rightsC 71 360 PR572 1150 1145 U572 140 1534 62 [([], 4294967295)]) (gapR PR612 1150 1224 U612 6 31) = true := by decide +kernel
theorem r572_0 : rightsC 71 360 PR572 1150 1145 U572 140 1534 62 [([], 4294967295)] = true := (and_t.mp ee1026).1
theorem g612_6 : gapR PR612 1150 1224 U612 6 31 = true := (and_t.mp ee1026).2
theorem ee559 : and (gapC PR467 1150 1149 U467 68 58) (gapC PR69 1090 986 U69 814 26) = true := by decide +kernel
theorem g467_68 : gapC PR467 1150 1149 U467 68 58 = true := (and_t.mp ee559).1
theorem g69_814 : gapC PR69 1090 986 U69 814 26 = true := (and_t.mp ee559).2
theorem g247_0 : gapC PR247 1150 1001 U247 0 384 = true := by decide +kernel
end N7

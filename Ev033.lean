import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1144 : and (smallC 136 71 360 1 true p12 [([], 4294967295)] PR12 1150 920 0 U12 185 2454 123899 3522) (and (rightsC 71 360 PR430 1150 979 U430 111 2101 996 [([], 4294967295)]) (and (rightsC 71 360 PR596 1150 1053 U596 161 2186 667 [([], 4294967295)]) (and (gapC PR450 1150 1123 U450 702 138) (and (rightsC 71 360 PR117 1150 1045 U117 98 2115 1056 [([], 4294967295)]) (and (smallC 136 71 360 1 true p206 [([], 4294967295)] PR206 1084 699 0 U206 135 2558 113807 7217) (gapR PR612 1150 1224 U612 152 47)))))) = true := by decide +kernel
theorem s12 : smallC 136 71 360 1 true p12 [([], 4294967295)] PR12 1150 920 0 U12 185 2454 123899 3522 = true := (and_t.mp ee1144).1
theorem r430_0 : rightsC 71 360 PR430 1150 979 U430 111 2101 996 [([], 4294967295)] = true := (and_t.mp (and_t.mp ee1144).2).1
theorem r596_0 : rightsC 71 360 PR596 1150 1053 U596 161 2186 667 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp ee1144).2).2).1
theorem g450_702 : gapC PR450 1150 1123 U450 702 138 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1144).2).2).2).1
theorem r117_0 : rightsC 71 360 PR117 1150 1045 U117 98 2115 1056 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1144).2).2).2).2).1
theorem s206 : smallC 136 71 360 1 true p206 [([], 4294967295)] PR206 1084 699 0 U206 135 2558 113807 7217 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1144).2).2).2).2).2).1
theorem g612_152 : gapR PR612 1150 1224 U612 152 47 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1144).2).2).2).2).2).2
theorem ee444 : and (gapC PR303 1150 1149 U303 573 156) (leftC 71 PR588 1150 1010 U588 999 [] 2147483647) = true := by decide +kernel
theorem g303_573 : gapC PR303 1150 1149 U303 573 156 = true := (and_t.mp ee444).1
theorem l588_0 : leftC 71 PR588 1150 1010 U588 999 [] 2147483647 = true := (and_t.mp ee444).2
theorem ee789 : and (rightsC 71 360 PR217 1150 1149 U217 111 1159 1250 [([29], 4294967295)]) (gapC PR457 1150 1068 U457 590 250) = true := by decide +kernel
theorem r217_0 : rightsC 71 360 PR217 1150 1149 U217 111 1159 1250 [([29], 4294967295)] = true := (and_t.mp ee789).1
theorem g457_590 : gapC PR457 1150 1068 U457 590 250 = true := (and_t.mp ee789).2
theorem g303_729 : gapC PR303 1150 1149 U303 729 95 = true := by decide +kernel
theorem r135_2 : rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([27, 29, 29, 29, 26, 29], 4294967295), ([26, 29, 29], 3623878655)] = true := by decide +kernel
end N7

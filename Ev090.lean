import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1131 : and (gapC PR421 1150 1046 U421 584 256) (and (smallC 136 71 360 1 true p372 [([], 4294967295)] PR372 1150 862 0 U372 190 1992 131553 3860) (and (rightsC 71 360 PR118 1150 1106 U118 190 2409 1734 [([], 4294967295)]) (rightsC 71 360 PR454 1150 1059 U454 140 2105 4158 [([], 4294967295)]))) = true := by decide +kernel
theorem g421_584 : gapC PR421 1150 1046 U421 584 256 = true := (and_t.mp ee1131).1
theorem s372 : smallC 136 71 360 1 true p372 [([], 4294967295)] PR372 1150 862 0 U372 190 1992 131553 3860 = true := (and_t.mp (and_t.mp ee1131).2).1
theorem r118_0 : rightsC 71 360 PR118 1150 1106 U118 190 2409 1734 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp ee1131).2).2).1
theorem r454_0 : rightsC 71 360 PR454 1150 1059 U454 140 2105 4158 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp ee1131).2).2).2
theorem ee848 : and (gapC PR612 1150 1224 U612 396 12) (smallC 136 71 360 1 true p144 [([], 4294967295)] PR144 1066 796 3 U144 185 30 116112 1948) = true := by decide +kernel
theorem g612_396 : gapC PR612 1150 1224 U612 396 12 = true := (and_t.mp ee848).1
theorem s144 : smallC 136 71 360 1 true p144 [([], 4294967295)] PR144 1066 796 3 U144 185 30 116112 1948 = true := (and_t.mp ee848).2
theorem ee481 : and (gapC PR610 1150 1149 U610 160 14) (leftC 71 PR174 1066 995 U174 995 [] 2147483647) = true := by decide +kernel
theorem g610_160 : gapC PR610 1150 1149 U610 160 14 = true := (and_t.mp ee481).1
theorem l174_0 : leftC 71 PR174 1066 995 U174 995 [] 2147483647 = true := (and_t.mp ee481).2
theorem g430_0 : gapC PR430 1150 979 U430 0 799 = true := by decide +kernel
theorem g560_616 : gapC PR560 1150 1149 U560 616 213 = true := by decide +kernel
end N7

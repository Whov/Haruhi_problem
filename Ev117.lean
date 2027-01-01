import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee48 : and (gapC PR84 1150 1143 U84 0 244) (leftC 71 PR26 1150 1019 U26 1019 [] 2147483647) = true := by decide +kernel
theorem g84_0 : gapC PR84 1150 1143 U84 0 244 = true := (and_t.mp ee48).1
theorem l26_0 : leftC 71 PR26 1150 1019 U26 1019 [] 2147483647 = true := (and_t.mp ee48).2
theorem ee644 : and (gapC PR560 1150 1149 U560 80 54) (gapC PR246 982 981 U246 807 33) = true := by decide +kernel
theorem g560_80 : gapC PR560 1150 1149 U560 80 54 = true := (and_t.mp ee644).1
theorem g246_807 : gapC PR246 982 981 U246 807 33 = true := (and_t.mp ee644).2
theorem ee991 : and (smallC 136 71 360 1 true p517 [([], 4294967295)] PR517 1150 1047 0 U517 140 3440 133797 2951) (rightsC 71 360 PR288 1150 1073 U288 111 1777 1040 [([], 4294967295)]) = true := by decide +kernel
theorem s517 : smallC 136 71 360 1 true p517 [([], 4294967295)] PR517 1150 1047 0 U517 140 3440 133797 2951 = true := (and_t.mp ee991).1
theorem r288_0 : rightsC 71 360 PR288 1150 1073 U288 111 1777 1040 [([], 4294967295)] = true := (and_t.mp ee991).2
theorem ee613 : and (gapC PR365 1150 1096 U365 528 312) (gapC PR422 1150 971 U422 778 62) = true := by decide +kernel
theorem g365_528 : gapC PR365 1150 1096 U365 528 312 = true := (and_t.mp ee613).1
theorem g422_778 : gapC PR422 1150 971 U422 778 62 = true := (and_t.mp ee613).2
theorem g416_552 : gapC PR416 1150 1149 U416 552 123 = true := by decide +kernel
end N7

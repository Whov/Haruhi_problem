import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee98 : and (gapC PR67 1150 1100 U67 0 261) (leftC 71 PR339 1150 1031 U339 1031 [] 2147483647) = true := by decide +kernel
theorem g67_0 : gapC PR67 1150 1100 U67 0 261 = true := (and_t.mp ee98).1
theorem l339_0 : leftC 71 PR339 1150 1031 U339 1031 [] 2147483647 = true := (and_t.mp ee98).2
theorem ee811 : and (smallC 136 71 360 1 true p412 [([], 4294967295)] PR412 1150 970 0 U412 111 3547 136035 2936) (gapC PR335 1150 1085 U335 564 276) = true := by decide +kernel
theorem s412 : smallC 136 71 360 1 true p412 [([], 4294967295)] PR412 1150 970 0 U412 111 3547 136035 2936 = true := (and_t.mp ee811).1
theorem g335_564 : gapC PR335 1150 1085 U335 564 276 = true := (and_t.mp ee811).2
theorem ee495 : and (gapC PR75 1150 1149 U75 0 154) (leftC 71 PR14 1150 1076 U14 1076 [] 2147483647) = true := by decide +kernel
theorem g75_0 : gapC PR75 1150 1149 U75 0 154 = true := (and_t.mp ee495).1
theorem l14_0 : leftC 71 PR14 1150 1076 U14 1076 [] 2147483647 = true := (and_t.mp ee495).2
theorem ee566 : and (gapC PR135 1150 1149 U135 80 72) (leftC 71 PR271 1150 1066 U271 1066 [] 2147483647) = true := by decide +kernel
theorem g135_80 : gapC PR135 1150 1149 U135 80 72 = true := (and_t.mp ee566).1
theorem l271_0 : leftC 71 PR271 1150 1066 U271 1066 [] 2147483647 = true := (and_t.mp ee566).2
theorem g433_0 : gapC PR433 1150 1065 U433 0 526 = true := by decide +kernel
end N7

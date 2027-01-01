import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee7 : and (gapC PR66 1150 1068 U66 0 468) (and (leftC 71 PR560 1150 1149 U560 1149 [] 2147483647) (leftC 71 PR394 1150 1007 U394 1007 [] 2147483647)) = true := by decide +kernel
theorem g66_0 : gapC PR66 1150 1068 U66 0 468 = true := (and_t.mp ee7).1
theorem l560_0 : leftC 71 PR560 1150 1149 U560 1149 [] 2147483647 = true := (and_t.mp (and_t.mp ee7).2).1
theorem l394_0 : leftC 71 PR394 1150 1007 U394 1007 [] 2147483647 = true := (and_t.mp (and_t.mp ee7).2).2
theorem ee1050 : and (smallC 136 71 360 1 true p440 [([], 4294967295)] PR440 1150 961 0 U440 98 1878 131944 2418) (rightsC 71 360 PR419 1150 1133 U419 140 1985 84 [([], 4294967295)]) = true := by decide +kernel
theorem s440 : smallC 136 71 360 1 true p440 [([], 4294967295)] PR440 1150 961 0 U440 98 1878 131944 2418 = true := (and_t.mp ee1050).1
theorem r419_0 : rightsC 71 360 PR419 1150 1133 U419 140 1985 84 [([], 4294967295)] = true := (and_t.mp ee1050).2
theorem ee1018 : and (rightsC 71 360 PR199 1150 1118 U199 111 2767 1450 [([], 4294967295)]) (gapC PR611 1150 1149 U611 132 20) = true := by decide +kernel
theorem r199_0 : rightsC 71 360 PR199 1150 1118 U199 111 2767 1450 [([], 4294967295)] = true := (and_t.mp ee1018).1
theorem g611_132 : gapC PR611 1150 1149 U611 132 20 = true := (and_t.mp ee1018).2
theorem g140_0 : gapC PR140 1066 1063 U140 0 377 = true := by decide +kernel
theorem g87_0 : gapC PR87 1150 1146 U87 0 215 = true := by decide +kernel
theorem g223_0 : gapC PR223 1150 1085 U223 0 840 = true := by decide +kernel
end N7

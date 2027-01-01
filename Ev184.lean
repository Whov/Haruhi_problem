import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee358 : and (gapC PR416 1150 1149 U416 194 132) (leftC 71 PR316 1150 1001 U316 1001 [] 2147483647) = true := by decide +kernel
theorem g416_194 : gapC PR416 1150 1149 U416 194 132 = true := (and_t.mp ee358).1
theorem l316_0 : leftC 71 PR316 1150 1001 U316 1001 [] 2147483647 = true := (and_t.mp ee358).2
theorem ee577 : and (gapC PR285 1150 1115 U285 0 840) (leftC 71 PR250 1150 1094 U250 1094 [] 2147483647) = true := by decide +kernel
theorem g285_0 : gapC PR285 1150 1115 U285 0 840 = true := (and_t.mp ee577).1
theorem l250_0 : leftC 71 PR250 1150 1094 U250 1094 [] 2147483647 = true := (and_t.mp ee577).2
theorem ee835 : and (gapC PR570 1150 1149 U570 589 251) (rightsC 71 360 PR171 1150 1072 U171 211 2332 1874 [([], 4294967295)]) = true := by decide +kernel
theorem g570_589 : gapC PR570 1150 1149 U570 589 251 = true := (and_t.mp ee835).1
theorem r171_0 : rightsC 71 360 PR171 1150 1072 U171 211 2332 1874 [([], 4294967295)] = true := (and_t.mp ee835).2
theorem ee1077 : and (smallC 136 71 360 1 true p346 [([], 4294967295)] PR346 1150 904 0 U346 177 986 128969 1886) (rightsC 71 360 PR323 1150 1052 U323 140 2373 206 [([], 4294967295)]) = true := by decide +kernel
theorem s346 : smallC 136 71 360 1 true p346 [([], 4294967295)] PR346 1150 904 0 U346 177 986 128969 1886 = true := (and_t.mp ee1077).1
theorem r323_0 : rightsC 71 360 PR323 1150 1052 U323 140 2373 206 [([], 4294967295)] = true := (and_t.mp ee1077).2
theorem g365_0 : gapC PR365 1150 1096 U365 0 126 = true := by decide +kernel
end N7

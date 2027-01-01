import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee198 : and (gapC PR274 1150 1115 U274 325 299) (leftC 71 PR596 1150 1053 U596 1053 [] 2147483647) = true := by decide +kernel
theorem g274_325 : gapC PR274 1150 1115 U274 325 299 = true := (and_t.mp ee198).1
theorem l596_0 : leftC 71 PR596 1150 1053 U596 1053 [] 2147483647 = true := (and_t.mp ee198).2
theorem ee367 : and (gapC PR579 1150 1070 U579 254 238) (leftC 71 PR240 1150 1056 U240 1056 [] 2147483647) = true := by decide +kernel
theorem g579_254 : gapC PR579 1150 1070 U579 254 238 = true := (and_t.mp ee367).1
theorem l240_0 : leftC 71 PR240 1150 1056 U240 1056 [] 2147483647 = true := (and_t.mp ee367).2
theorem ee1055 : and (rightsC 71 360 PR467 1150 1149 U467 182 1207 1734 [([29], 4294967295)]) (gapC PR309 1150 1071 U309 492 348) = true := by decide +kernel
theorem r467_1 : rightsC 71 360 PR467 1150 1149 U467 182 1207 1734 [([29], 4294967295)] = true := (and_t.mp ee1055).1
theorem g309_492 : gapC PR309 1150 1071 U309 492 348 = true := (and_t.mp ee1055).2
theorem ee976 : and (gapC PR224 1150 1117 U224 432 408) (smallC 136 71 360 1 true p292 [([], 4294967295)] PR292 1150 905 0 U292 177 2288 128843 2013) = true := by decide +kernel
theorem g224_432 : gapC PR224 1150 1117 U224 432 408 = true := (and_t.mp ee976).1
theorem s292 : smallC 136 71 360 1 true p292 [([], 4294967295)] PR292 1150 905 0 U292 177 2288 128843 2013 = true := (and_t.mp ee976).2
theorem g33_254 : gapC PR33 1150 1083 U33 254 223 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee8 : and (gapC PR211 1090 1082 U211 0 183) (and (leftC 71 PR561 1150 975 U561 975 [] 2147483647) (leftC 71 PR395 1090 1019 U395 1019 [] 2147483647)) = true := by decide +kernel
theorem g211_0 : gapC PR211 1090 1082 U211 0 183 = true := (and_t.mp ee8).1
theorem l561_0 : leftC 71 PR561 1150 975 U561 975 [] 2147483647 = true := (and_t.mp (and_t.mp ee8).2).1
theorem l395_0 : leftC 71 PR395 1090 1019 U395 1019 [] 2147483647 = true := (and_t.mp (and_t.mp ee8).2).2
theorem ee297 : and (gapC PR229 1150 1082 U229 0 257) (leftC 71 PR184 1150 1011 U184 1011 [] 2147483647) = true := by decide +kernel
theorem g229_0 : gapC PR229 1150 1082 U229 0 257 = true := (and_t.mp ee297).1
theorem l184_0 : leftC 71 PR184 1150 1011 U184 1011 [] 2147483647 = true := (and_t.mp ee297).2
theorem ee837 : and (smallC 136 71 360 1 true p584 [([], 4294967295)] PR584 1150 1010 0 U584 190 1878 133172 2389) (gapC PR469 1150 1038 U469 617 223) = true := by decide +kernel
theorem s584 : smallC 136 71 360 1 true p584 [([], 4294967295)] PR584 1150 1010 0 U584 190 1878 133172 2389 = true := (and_t.mp ee837).1
theorem g469_617 : gapC PR469 1150 1038 U469 617 223 = true := (and_t.mp ee837).2
theorem g421_326 : gapC PR421 1150 1046 U421 326 258 = true := by decide +kernel
theorem g607_392 : gapC PR607 1150 1108 U607 392 103 = true := by decide +kernel
theorem g610_504 : gapC PR610 1150 1149 U610 504 12 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee433 : and (gapC PR523 1150 1087 U523 265 253) (leftC 71 PR243 1150 1053 U243 1053 [] 2147483647) = true := by decide +kernel
theorem g523_265 : gapC PR523 1150 1087 U523 265 253 = true := (and_t.mp ee433).1
theorem l243_0 : leftC 71 PR243 1150 1053 U243 1053 [] 2147483647 = true := (and_t.mp ee433).2
theorem ee284 : and (gapC PR370 1150 1127 U370 290 244) (leftC 71 PR413 1150 1012 U413 1012 [] 2147483647) = true := by decide +kernel
theorem g370_290 : gapC PR370 1150 1127 U370 290 244 = true := (and_t.mp ee284).1
theorem l413_0 : leftC 71 PR413 1150 1012 U413 1012 [] 2147483647 = true := (and_t.mp ee284).2
theorem ee829 : and (rightsC 71 360 PR610 1150 1149 U610 324 1383 1922 [([27, 29, 29, 29], 4294967295)]) (smallC 136 71 360 1 true p134 [([], 4294967295)] PR134 1150 900 0 U134 235 4708 124448 1803) = true := by decide +kernel
theorem r610_1 : rightsC 71 360 PR610 1150 1149 U610 324 1383 1922 [([27, 29, 29, 29], 4294967295)] = true := (and_t.mp ee829).1
theorem s134 : smallC 136 71 360 1 true p134 [([], 4294967295)] PR134 1150 900 0 U134 235 4708 124448 1803 = true := (and_t.mp ee829).2
theorem ee945 : and (smallC 136 71 360 1 true p525 [([], 4294967295)] PR525 1150 961 0 U525 169 1742 131450 2912) (gapC PR194 1150 1054 U194 548 292) = true := by decide +kernel
theorem s525 : smallC 136 71 360 1 true p525 [([], 4294967295)] PR525 1150 961 0 U525 169 1742 131450 2912 = true := (and_t.mp ee945).1
theorem g194_548 : gapC PR194 1150 1054 U194 548 292 = true := (and_t.mp ee945).2
theorem g608_0 : gapC PR608 1150 1034 U608 0 326 = true := by decide +kernel
end N7

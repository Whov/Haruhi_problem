import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee302 : and (gapC PR471 1150 1041 U471 0 494) (leftC 71 PR608 1150 1034 U608 1034 [] 2147483647) = true := by decide +kernel
theorem g471_0 : gapC PR471 1150 1041 U471 0 494 = true := (and_t.mp ee302).1
theorem l608_0 : leftC 71 PR608 1150 1034 U608 1034 [] 2147483647 = true := (and_t.mp ee302).2
theorem ee643 : and (gapC PR215 1066 1065 U215 554 12) (smallC 136 71 360 1 true p208 [([], 4294967295)] PR208 1150 942 0 U208 367 3993 109355 838) = true := by decide +kernel
theorem g215_554 : gapC PR215 1066 1065 U215 554 12 = true := (and_t.mp ee643).1
theorem s208 : smallC 136 71 360 1 true p208 [([], 4294967295)] PR208 1150 942 0 U208 367 3993 109355 838 = true := (and_t.mp ee643).2
theorem ee981 : and (smallC 136 71 360 1 true p446 [([], 4294967295)] PR446 1150 949 0 U446 119 1842 133593 1907) (rightsC 71 360 PR102 1150 1149 U102 182 2376 3050 [([], 4294967295)]) = true := by decide +kernel
theorem s446 : smallC 136 71 360 1 true p446 [([], 4294967295)] PR446 1150 949 0 U446 119 1842 133593 1907 = true := (and_t.mp ee981).1
theorem r102_0 : rightsC 71 360 PR102 1150 1149 U102 182 2376 3050 [([], 4294967295)] = true := (and_t.mp ee981).2
theorem ee959 : and (smallC 136 71 360 1 true p531 [([], 4294967295)] PR531 1150 1001 0 U531 177 434 127958 2994) (rightsC 71 360 PR314 1150 1068 U314 111 2740 3302 [([], 4294967295)]) = true := by decide +kernel
theorem s531 : smallC 136 71 360 1 true p531 [([], 4294967295)] PR531 1150 1001 0 U531 177 434 127958 2994 = true := (and_t.mp ee959).1
theorem r314_0 : rightsC 71 360 PR314 1150 1068 U314 111 2740 3302 [([], 4294967295)] = true := (and_t.mp ee959).2
theorem g468_264 : gapC PR468 1150 1097 U468 264 110 = true := by decide +kernel
end N7

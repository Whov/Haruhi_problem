import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee232 : and (gapC PR11 1150 1111 U11 413 291) (leftC 71 PR204 1150 983 U204 983 [] 2147483647) = true := by decide +kernel
theorem g11_413 : gapC PR11 1150 1111 U11 413 291 = true := (and_t.mp ee232).1
theorem l204_0 : leftC 71 PR204 1150 983 U204 983 [] 2147483647 = true := (and_t.mp ee232).2
theorem ee638 : and (gapC PR174 1066 995 U174 0 840) (leftC 71 PR283 1150 1147 U283 1147 [] 2147483647) = true := by decide +kernel
theorem g174_0 : gapC PR174 1066 995 U174 0 840 = true := (and_t.mp ee638).1
theorem l283_0 : leftC 71 PR283 1150 1147 U283 1147 [] 2147483647 = true := (and_t.mp ee638).2
theorem ee906 : and (rightsC 71 360 PR608 1150 1034 U608 111 2119 1136 [([], 3758096383), ([29], 3758096383)]) (gapC PR609 1150 1018 U609 570 270) = true := by decide +kernel
theorem r608_0 : rightsC 71 360 PR608 1150 1034 U608 111 2119 1136 [([], 3758096383), ([29], 3758096383)] = true := (and_t.mp ee906).1
theorem g609_570 : gapC PR609 1150 1018 U609 570 270 = true := (and_t.mp ee906).2
theorem ee562 : and (gapC PR416 1150 1149 U416 414 80) (smallC 136 71 360 1 true p42 [([], 4294967295)] PR42 1066 873 0 U42 373 4716 79952 872) = true := by decide +kernel
theorem g416_414 : gapC PR416 1150 1149 U416 414 80 = true := (and_t.mp ee562).1
theorem s42 : smallC 136 71 360 1 true p42 [([], 4294967295)] PR42 1066 873 0 U42 373 4716 79952 872 = true := (and_t.mp ee562).2
theorem g327_244 : gapC PR327 1150 1060 U327 244 184 = true := by decide +kernel
end N7

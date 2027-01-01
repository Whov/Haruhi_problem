import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee4 : and (gapC PR594 1150 1042 U594 0 838) (leftC 71 PR28 1150 1149 U28 1149 [] 2147483647) = true := by decide +kernel
theorem g594_0 : gapC PR594 1150 1042 U594 0 838 = true := (and_t.mp ee4).1
theorem l28_0 : leftC 71 PR28 1150 1149 U28 1149 [] 2147483647 = true := (and_t.mp ee4).2
theorem ee429 : and (gapC PR610 1150 1149 U610 531 23) (gapC PR300 1150 1143 U300 839 1) = true := by decide +kernel
theorem g610_531 : gapC PR610 1150 1149 U610 531 23 = true := (and_t.mp ee429).1
theorem g300_839 : gapC PR300 1150 1143 U300 839 1 = true := (and_t.mp ee429).2
theorem ee618 : and (gapC PR215 1066 1065 U215 314 48) (leftC 71 PR330 1150 1123 U330 1123 [] 2147483647) = true := by decide +kernel
theorem g215_314 : gapC PR215 1066 1065 U215 314 48 = true := (and_t.mp ee618).1
theorem l330_0 : leftC 71 PR330 1150 1123 U330 1123 [] 2147483647 = true := (and_t.mp ee618).2
theorem ee936 : and (smallC 136 71 360 1 true p253 [([], 4294967295)] PR253 1150 957 0 U253 119 1122 133773 1735) (gapC PR307 1150 1082 U307 496 344) = true := by decide +kernel
theorem s253 : smallC 136 71 360 1 true p253 [([], 4294967295)] PR253 1150 957 0 U253 119 1122 133773 1735 = true := (and_t.mp ee936).1
theorem g307_496 : gapC PR307 1150 1082 U307 496 344 = true := (and_t.mp ee936).2
theorem s589 : smallC 136 71 360 1 true p589 [([], 4294967295)] PR589 1150 979 0 U589 140 156 134531 2149 = true := by decide +kernel
end N7

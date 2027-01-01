import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee178 : and (gapC PR316 1150 1001 U316 0 496) (leftC 71 PR25 1150 1016 U25 1016 [] 2147483647) = true := by decide +kernel
theorem g316_0 : gapC PR316 1150 1001 U316 0 496 = true := (and_t.mp ee178).1
theorem l25_0 : leftC 71 PR25 1150 1016 U25 1016 [] 2147483647 = true := (and_t.mp ee178).2
theorem ee977 : and (smallC 136 71 360 1 true p409 [([], 4294967295)] PR409 1150 957 0 U409 227 1742 128066 1692) (smallC 136 71 360 1 true p475 [([], 4294967295)] PR475 1150 905 0 U475 140 409 132269 4337) = true := by decide +kernel
theorem s409 : smallC 136 71 360 1 true p409 [([], 4294967295)] PR409 1150 957 0 U409 227 1742 128066 1692 = true := (and_t.mp ee977).1
theorem s475 : smallC 136 71 360 1 true p475 [([], 4294967295)] PR475 1150 905 0 U475 140 409 132269 4337 = true := (and_t.mp ee977).2
theorem ee551 : and (gapC PR215 1066 1065 U215 414 12) (gapC PR321 1090 1016 U321 782 58) = true := by decide +kernel
theorem g215_414 : gapC PR215 1066 1065 U215 414 12 = true := (and_t.mp ee551).1
theorem g321_782 : gapC PR321 1090 1016 U321 782 58 = true := (and_t.mp ee551).2
theorem ee558 : and (gapC PR209 1150 1106 U209 246 186) (leftC 71 PR466 1150 1020 U466 1020 [] 2147483647) = true := by decide +kernel
theorem g209_246 : gapC PR209 1150 1106 U209 246 186 = true := (and_t.mp ee558).1
theorem l466_0 : leftC 71 PR466 1150 1020 U466 1020 [] 2147483647 = true := (and_t.mp ee558).2
theorem g561_0 : gapC PR561 1150 975 U561 0 492 = true := by decide +kernel
end N7

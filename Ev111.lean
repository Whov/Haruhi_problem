import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee6 : and (gapC PR209 1150 1106 U209 0 246) (leftC 71 PR96 1150 1075 U96 1075 [] 2147483647) = true := by decide +kernel
theorem g209_0 : gapC PR209 1150 1106 U209 0 246 = true := (and_t.mp ee6).1
theorem l96_0 : leftC 71 PR96 1150 1075 U96 1075 [] 2147483647 = true := (and_t.mp ee6).2
theorem ee589 : and (gapC PR610 1150 1149 U610 399 11) (leftC 71 PR503 1150 1077 U503 1077 [] 2147483647) = true := by decide +kernel
theorem g610_399 : gapC PR610 1150 1149 U610 399 11 = true := (and_t.mp ee589).1
theorem l503_0 : leftC 71 PR503 1150 1077 U503 1077 [] 2147483647 = true := (and_t.mp ee589).2
theorem ee1095 : and (rightsC 71 360 PR145 1150 1066 U145 182 2779 3048 [([], 4294967295)]) (smallC 136 71 360 1 true p540 [([], 4294967295)] PR540 1150 947 0 U540 169 3678 131715 2633) = true := by decide +kernel
theorem r145_0 : rightsC 71 360 PR145 1150 1066 U145 182 2779 3048 [([], 4294967295)] = true := (and_t.mp ee1095).1
theorem s540 : smallC 136 71 360 1 true p540 [([], 4294967295)] PR540 1150 947 0 U540 169 3678 131715 2633 = true := (and_t.mp ee1095).2
theorem ee515 : and (gapC PR313 1150 1149 U313 132 182) (leftC 71 PR162 1150 1062 U162 1062 [] 2147483647) = true := by decide +kernel
theorem g313_132 : gapC PR313 1150 1149 U313 132 182 = true := (and_t.mp ee515).1
theorem l162_0 : leftC 71 PR162 1150 1062 U162 1062 [] 2147483647 = true := (and_t.mp ee515).2
theorem g283_194 : gapC PR283 1150 1147 U283 194 244 = true := by decide +kernel
end N7

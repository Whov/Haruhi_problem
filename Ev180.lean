import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee243 : and (gapC PR522 1150 1040 U522 0 486) (leftC 71 PR197 1150 1086 U197 1086 [] 2147483647) = true := by decide +kernel
theorem g522_0 : gapC PR522 1150 1040 U522 0 486 = true := (and_t.mp ee243).1
theorem l197_0 : leftC 71 PR197 1150 1086 U197 1086 [] 2147483647 = true := (and_t.mp ee243).2
theorem ee386 : and (gapC PR612 1150 1224 U612 338 28) (gapC PR230 1150 1085 U230 833 7) = true := by decide +kernel
theorem g612_338 : gapC PR612 1150 1224 U612 338 28 = true := (and_t.mp ee386).1
theorem g230_833 : gapC PR230 1150 1085 U230 833 7 = true := (and_t.mp ee386).2
theorem ee521 : and (rightsC 71 360 PR28 1150 1149 U28 182 2828 3770 [([27, 29, 29, 29], 4294967295), ([], 4160749567), ([27], 3758096383), ([27, 29], 3758096383)]) (leftC 71 PR123 1150 1008 U123 1008 [] 2147483647) = true := by decide +kernel
theorem r28_0 : rightsC 71 360 PR28 1150 1149 U28 182 2828 3770 [([27, 29, 29, 29], 4294967295), ([], 4160749567), ([27], 3758096383), ([27, 29], 3758096383)] = true := (and_t.mp ee521).1
theorem l123_0 : leftC 71 PR123 1150 1008 U123 1008 [] 2147483647 = true := (and_t.mp ee521).2
theorem ee957 : and (gapC PR170 1150 1147 U170 394 446) (gapC PR482 1150 1029 U482 620 220) = true := by decide +kernel
theorem g170_394 : gapC PR170 1150 1147 U170 394 446 = true := (and_t.mp ee957).1
theorem g482_620 : gapC PR482 1150 1029 U482 620 220 = true := (and_t.mp ee957).2
theorem g269_0 : gapC PR269 1150 1125 U269 0 326 = true := by decide +kernel
end N7

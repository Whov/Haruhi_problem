import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee427 : and (gapC PR467 1150 1149 U467 276 74) (rightsC 71 360 PR38 1150 1112 U38 161 1344 1862 [([], 4294967295)]) = true := by decide +kernel
theorem g467_276 : gapC PR467 1150 1149 U467 276 74 = true := (and_t.mp ee427).1
theorem r38_0 : rightsC 71 360 PR38 1150 1112 U38 161 1344 1862 [([], 4294967295)] = true := (and_t.mp ee427).2
theorem ee471 : and (gapC PR610 1150 1149 U610 194 15) (leftC 71 PR183 1066 1033 U183 1033 [] 2147483647) = true := by decide +kernel
theorem g610_194 : gapC PR610 1150 1149 U610 194 15 = true := (and_t.mp ee471).1
theorem l183_0 : leftC 71 PR183 1066 1033 U183 1033 [] 2147483647 = true := (and_t.mp ee471).2
theorem ee580 : and (gapC PR560 1150 1149 U560 366 20) (leftC 71 PR256 1150 1085 U256 1085 [] 2147483647) = true := by decide +kernel
theorem g560_366 : gapC PR560 1150 1149 U560 366 20 = true := (and_t.mp ee580).1
theorem l256_0 : leftC 71 PR256 1150 1085 U256 1085 [] 2147483647 = true := (and_t.mp ee580).2
theorem ee585 : and (gapC PR599 1150 1144 U599 156 144) (gapC PR473 1150 1021 U473 746 94) = true := by decide +kernel
theorem g599_156 : gapC PR599 1150 1144 U599 156 144 = true := (and_t.mp ee585).1
theorem g473_746 : gapC PR473 1150 1021 U473 746 94 = true := (and_t.mp ee585).2
theorem g14_0 : gapC PR14 1150 1076 U14 0 368 = true := by decide +kernel
end N7

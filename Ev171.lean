import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee454 : and (gapC PR612 1150 1224 U612 318 6) (leftC 71 PR305 1150 1129 U305 1129 [] 2147483647) = true := by decide +kernel
theorem g612_318 : gapC PR612 1150 1224 U612 318 6 = true := (and_t.mp ee454).1
theorem l305_0 : leftC 71 PR305 1150 1129 U305 1129 [] 2147483647 = true := (and_t.mp ee454).2
theorem ee808 : and (gapC PR217 1150 1149 U217 0 120) (smallC 136 71 360 1 true p508 [([], 4294967295)] PR508 1000 637 0 U508 190 972 110488 7150) = true := by decide +kernel
theorem g217_0 : gapC PR217 1150 1149 U217 0 120 = true := (and_t.mp ee808).1
theorem s508 : smallC 136 71 360 1 true p508 [([], 4294967295)] PR508 1000 637 0 U508 190 972 110488 7150 = true := (and_t.mp ee808).2
theorem ee916 : and (gapC PR39 1150 1058 U39 396 444) (rightsC 71 360 PR522 1150 1040 U522 140 2263 750 [([], 4294967295)]) = true := by decide +kernel
theorem g39_396 : gapC PR39 1150 1058 U39 396 444 = true := (and_t.mp ee916).1
theorem r522_0 : rightsC 71 360 PR522 1150 1040 U522 140 2263 750 [([], 4294967295)] = true := (and_t.mp ee916).2
theorem ee831 : and (smallC 136 71 360 1 true p418 [([], 4294967295)] PR418 1150 979 0 U418 119 326 133836 1694) (rightsC 71 360 PR496 982 981 U496 169 5036 1712 [([], 3758096383)]) = true := by decide +kernel
theorem s418 : smallC 136 71 360 1 true p418 [([], 4294967295)] PR418 1150 979 0 U418 119 326 133836 1694 = true := (and_t.mp ee831).1
theorem r496_0 : rightsC 71 360 PR496 982 981 U496 169 5036 1712 [([], 3758096383)] = true := (and_t.mp ee831).2
theorem g145_0 : gapC PR145 1150 1066 U145 0 390 = true := by decide +kernel
end N7

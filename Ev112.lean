import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee11 : and (gapC PR444 1150 1087 U444 0 565) (leftC 71 PR529 1150 1095 U529 1095 [] 2147483647) = true := by decide +kernel
theorem g444_0 : gapC PR444 1150 1087 U444 0 565 = true := (and_t.mp ee11).1
theorem l529_0 : leftC 71 PR529 1150 1095 U529 1095 [] 2147483647 = true := (and_t.mp ee11).2
theorem ee731 : and (gapC PR416 1150 1149 U416 0 86) (rightsC 71 360 PR356 1150 982 U356 190 2518 1278 [([], 4294967295)]) = true := by decide +kernel
theorem g416_0 : gapC PR416 1150 1149 U416 0 86 = true := (and_t.mp ee731).1
theorem r356_0 : rightsC 71 360 PR356 1150 982 U356 190 2518 1278 [([], 4294967295)] = true := (and_t.mp ee731).2
theorem ee754 : and (smallC 136 71 360 1 true p506 [([], 3758096383)] PR506 1150 923 0 U506 182 1848 135288 3636) (smallC 136 71 360 1 true p463 [([], 4294967295)] PR463 1066 772 0 U463 230 1496 107986 1519) = true := by decide +kernel
theorem s506 : smallC 136 71 360 1 true p506 [([], 3758096383)] PR506 1150 923 0 U506 182 1848 135288 3636 = true := (and_t.mp ee754).1
theorem s463 : smallC 136 71 360 1 true p463 [([], 4294967295)] PR463 1066 772 0 U463 230 1496 107986 1519 = true := (and_t.mp ee754).2
theorem ee563 : and (gapC PR454 1150 1059 U454 0 840) (leftC 71 PR455 1150 1106 U455 1106 [] 2147483647) = true := by decide +kernel
theorem g454_0 : gapC PR454 1150 1059 U454 0 840 = true := (and_t.mp ee563).1
theorem l455_0 : leftC 71 PR455 1150 1106 U455 1106 [] 2147483647 = true := (and_t.mp ee563).2
theorem g81_0 : gapC PR81 1066 1064 U81 0 410 = true := by decide +kernel
end N7

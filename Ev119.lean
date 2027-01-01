import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee92 : and (gapC PR336 1150 1146 U336 0 209) (leftC 71 PR294 1150 1129 U294 1129 [] 2147483647) = true := by decide +kernel
theorem g336_0 : gapC PR336 1150 1146 U336 0 209 = true := (and_t.mp ee92).1
theorem l294_0 : leftC 71 PR294 1150 1129 U294 1129 [] 2147483647 = true := (and_t.mp ee92).2
theorem ee787 : and (gapC PR363 1150 1149 U363 416 24) (gapC PR265 1150 1002 U265 595 245) = true := by decide +kernel
theorem g363_416 : gapC PR363 1150 1149 U363 416 24 = true := (and_t.mp ee787).1
theorem g265_595 : gapC PR265 1150 1002 U265 595 245 = true := (and_t.mp ee787).2
theorem ee995 : and (rightsC 71 360 PR560 1150 1149 U560 324 1457 1200 [([27, 29], 4294967295)]) (rightsC 71 360 PR491 1150 1001 U491 219 1672 1806 [([], 4294967295)]) = true := by decide +kernel
theorem r560_1 : rightsC 71 360 PR560 1150 1149 U560 324 1457 1200 [([27, 29], 4294967295)] = true := (and_t.mp ee995).1
theorem r491_0 : rightsC 71 360 PR491 1150 1001 U491 219 1672 1806 [([], 4294967295)] = true := (and_t.mp ee995).2
theorem ee1112 : and (rightsC 71 360 PR233 1150 1085 U233 190 2562 1734 [([], 4294967295)]) (gapC PR561 1150 975 U561 492 348) = true := by decide +kernel
theorem r233_0 : rightsC 71 360 PR233 1150 1085 U233 190 2562 1734 [([], 4294967295)] = true := (and_t.mp ee1112).1
theorem g561_492 : gapC PR561 1150 975 U561 492 348 = true := (and_t.mp ee1112).2
theorem g507_264 : gapC PR507 1150 1058 U507 264 224 = true := by decide +kernel
end N7

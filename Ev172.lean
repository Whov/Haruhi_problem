import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee455 : and (gapC PR436 1150 1149 U436 390 102) (leftC 71 PR491 1150 1001 U491 1001 [] 2147483647) = true := by decide +kernel
theorem g436_390 : gapC PR436 1150 1149 U436 390 102 = true := (and_t.mp ee455).1
theorem l491_0 : leftC 71 PR491 1150 1001 U491 1001 [] 2147483647 = true := (and_t.mp ee455).2
theorem ee856 : and (gapC PR124 1150 1146 U124 0 152) (rightsC 71 360 PR112 1150 1129 U112 111 2198 1615 [([], 4294967295)]) = true := by decide +kernel
theorem g124_0 : gapC PR124 1150 1146 U124 0 152 = true := (and_t.mp ee856).1
theorem r112_0 : rightsC 71 360 PR112 1150 1129 U112 111 2198 1615 [([], 4294967295)] = true := (and_t.mp ee856).2
theorem ee788 : and (gapC PR560 1150 1149 U560 314 10) (gapC PR94 1150 1148 U94 675 165) = true := by decide +kernel
theorem g560_314 : gapC PR560 1150 1149 U560 314 10 = true := (and_t.mp ee788).1
theorem g94_675 : gapC PR94 1150 1148 U94 675 165 = true := (and_t.mp ee788).2
theorem ee588 : and (gapC PR303 1150 1149 U303 324 86) (gapC PR258 1150 1139 U258 787 53) = true := by decide +kernel
theorem g303_324 : gapC PR303 1150 1149 U303 324 86 = true := (and_t.mp ee588).1
theorem g258_787 : gapC PR258 1150 1139 U258 787 53 = true := (and_t.mp ee588).2
theorem g458_0 : gapC PR458 1150 1042 U458 0 350 = true := by decide +kernel
end N7

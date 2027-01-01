import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee799 : and (smallC 136 71 360 1 true p449 [([], 4294967295)] PR449 1150 991 0 U449 169 367 132486 1906) (smallC 136 71 360 1 true p105 [([], 4294967295)] PR105 796 624 0 U105 119 3292 86317 7440) = true := by decide +kernel
theorem s449 : smallC 136 71 360 1 true p449 [([], 4294967295)] PR449 1150 991 0 U449 169 367 132486 1906 = true := (and_t.mp ee799).1
theorem s105 : smallC 136 71 360 1 true p105 [([], 4294967295)] PR105 796 624 0 U105 119 3292 86317 7440 = true := (and_t.mp ee799).2
theorem ee1030 : and (gapC PR460 1066 1026 U460 390 450) (gapC PR416 1150 1149 U416 675 165) = true := by decide +kernel
theorem g460_390 : gapC PR460 1066 1026 U460 390 450 = true := (and_t.mp ee1030).1
theorem g416_675 : gapC PR416 1150 1149 U416 675 165 = true := (and_t.mp ee1030).2
theorem ee698 : and (gapC PR283 1150 1147 U283 438 402) (leftC 71 PR332 1150 1099 U332 1099 [] 2147483647) = true := by decide +kernel
theorem g283_438 : gapC PR283 1150 1147 U283 438 402 = true := (and_t.mp ee698).1
theorem l332_0 : leftC 71 PR332 1150 1099 U332 1099 [] 2147483647 = true := (and_t.mp ee698).2
theorem ee510 : and (gapC PR419 1150 1133 U419 0 492) (leftC 71 PR176 1150 1074 U176 1074 [] 2147483647) = true := by decide +kernel
theorem g419_0 : gapC PR419 1150 1133 U419 0 492 = true := (and_t.mp ee510).1
theorem l176_0 : leftC 71 PR176 1150 1074 U176 1074 [] 2147483647 = true := (and_t.mp ee510).2
theorem g482_0 : gapC PR482 1150 1029 U482 0 270 = true := by decide +kernel
end N7

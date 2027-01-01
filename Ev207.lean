import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee743 : and (gapC PR611 1150 1149 U611 436 68) (smallC 136 71 360 1 true p203 [([], 4294967295)] PR203 1084 699 0 U203 135 2558 113807 7217) = true := by decide +kernel
theorem g611_436 : gapC PR611 1150 1149 U611 436 68 = true := (and_t.mp ee743).1
theorem s203 : smallC 136 71 360 1 true p203 [([], 4294967295)] PR203 1084 699 0 U203 135 2558 113807 7217 = true := (and_t.mp ee743).2
theorem ee1045 : and (rightsC 71 360 PR61 1150 1148 U61 232 1543 1686 [([], 4294967295)]) (rightsC 71 360 PR152 1150 1039 U152 161 2398 3768 [([], 4294967295)]) = true := by decide +kernel
theorem r61_0 : rightsC 71 360 PR61 1150 1148 U61 232 1543 1686 [([], 4294967295)] = true := (and_t.mp ee1045).1
theorem r152_0 : rightsC 71 360 PR152 1150 1039 U152 161 2398 3768 [([], 4294967295)] = true := (and_t.mp ee1045).2
theorem ee726 : and (smallC 136 71 360 1 true p590 [([], 4294967295)] PR590 1150 1029 0 U590 140 667 134331 2399) (smallC 136 71 360 1 true p59 [([], 4294967295)] PR59 1150 980 0 U59 238 3026 112946 1885) = true := by decide +kernel
theorem s590 : smallC 136 71 360 1 true p590 [([], 4294967295)] PR590 1150 1029 0 U590 140 667 134331 2399 = true := (and_t.mp ee726).1
theorem s59 : smallC 136 71 360 1 true p59 [([], 4294967295)] PR59 1150 980 0 U59 238 3026 112946 1885 = true := (and_t.mp ee726).2
theorem ee556 : and (gapC PR612 1150 1224 U612 536 6) (leftC 71 PR481 1150 1073 U481 1073 [] 2147483647) = true := by decide +kernel
theorem g612_536 : gapC PR612 1150 1224 U612 536 6 = true := (and_t.mp ee556).1
theorem l481_0 : leftC 71 PR481 1150 1073 U481 1073 [] 2147483647 = true := (and_t.mp ee556).2
theorem g330_0 : gapC PR330 1150 1123 U330 0 440 = true := by decide +kernel
end N7

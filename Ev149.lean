import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee323 : and (gapC PR611 1150 1149 U611 536 90) (gapC PR338 1150 987 U338 830 10) = true := by decide +kernel
theorem g611_536 : gapC PR611 1150 1149 U611 536 90 = true := (and_t.mp ee323).1
theorem g338_830 : gapC PR338 1150 987 U338 830 10 = true := (and_t.mp ee323).2
theorem ee666 : and (smallC 136 71 360 1 true p302 [([], 4294967295)] PR302 1150 982 0 U302 169 367 132654 1729) (leftC 71 PR421 1150 1046 U421 1046 [] 2147483647) = true := by decide +kernel
theorem s302 : smallC 136 71 360 1 true p302 [([], 4294967295)] PR302 1150 982 0 U302 169 367 132654 1729 = true := (and_t.mp ee666).1
theorem l421_0 : leftC 71 PR421 1150 1046 U421 1046 [] 2147483647 = true := (and_t.mp ee666).2
theorem ee999 : and (gapC PR610 1150 1149 U610 62 16) (rightsC 71 360 PR482 1150 1029 U482 111 2297 1110 [([], 4294967295)]) = true := by decide +kernel
theorem g610_62 : gapC PR610 1150 1149 U610 62 16 = true := (and_t.mp ee999).1
theorem r482_0 : rightsC 71 360 PR482 1150 1029 U482 111 2297 1110 [([], 4294967295)] = true := (and_t.mp ee999).2
theorem ee946 : and (gapC PR214 1150 1076 U214 423 417) (rightsC 71 360 PR580 1150 1081 U580 169 4715 1878 [([], 4294967295)]) = true := by decide +kernel
theorem g214_423 : gapC PR214 1150 1076 U214 423 417 = true := (and_t.mp ee946).1
theorem r580_0 : rightsC 71 360 PR580 1150 1081 U580 169 4715 1878 [([], 4294967295)] = true := (and_t.mp ee946).2
theorem g462_0 : gapC PR462 1066 1063 U462 0 528 = true := by decide +kernel
end N7

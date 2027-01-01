import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee174 : and (gapC PR125 1150 1084 U125 271 263) (leftC 71 PR583 1150 1007 U583 1007 [] 2147483647) = true := by decide +kernel
theorem g125_271 : gapC PR125 1150 1084 U125 271 263 = true := (and_t.mp ee174).1
theorem l583_0 : leftC 71 PR583 1150 1007 U583 1007 [] 2147483647 = true := (and_t.mp ee174).2
theorem ee938 : and (rightsC 71 360 PR560 1150 1149 U560 324 1457 1200 [([], 4160749567)]) (rightsC 71 360 PR611 1150 1149 U611 182 1049 3974 [([27], 4294967295)]) = true := by decide +kernel
theorem r560_0 : rightsC 71 360 PR560 1150 1149 U560 324 1457 1200 [([], 4160749567)] = true := (and_t.mp ee938).1
theorem r611_3 : rightsC 71 360 PR611 1150 1149 U611 182 1049 3974 [([27], 4294967295)] = true := (and_t.mp ee938).2
theorem ee469 : and (gapC PR153 1150 1057 U153 0 558) (leftC 71 PR473 1150 1021 U473 1021 [] 2147483647) = true := by decide +kernel
theorem g153_0 : gapC PR153 1150 1057 U153 0 558 = true := (and_t.mp ee469).1
theorem l473_0 : leftC 71 PR473 1150 1021 U473 1021 [] 2147483647 = true := (and_t.mp ee469).2
theorem ee1111 : and (rightsC 71 360 PR230 1150 1085 U230 190 2562 1734 [([], 4294967295)]) (gapR PR610 1150 1149 U610 78 61) = true := by decide +kernel
theorem r230_0 : rightsC 71 360 PR230 1150 1085 U230 190 2562 1734 [([], 4294967295)] = true := (and_t.mp ee1111).1
theorem g610_78 : gapR PR610 1150 1149 U610 78 61 = true := (and_t.mp ee1111).2
theorem g474_0 : gapC PR474 1150 1105 U474 0 566 = true := by decide +kernel
end N7

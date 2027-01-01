import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee14 : and (gapC PR395 1090 1019 U395 460 293) (and (leftC 71 PR572 1150 1145 U572 1145 [] 2147483647) (leftC 71 PR576 1150 1008 U576 1008 [] 2147483647)) = true := by decide +kernel
theorem g395_460 : gapC PR395 1090 1019 U395 460 293 = true := (and_t.mp ee14).1
theorem l572_0 : leftC 71 PR572 1150 1145 U572 1145 [] 2147483647 = true := (and_t.mp (and_t.mp ee14).2).1
theorem l576_0 : leftC 71 PR576 1150 1008 U576 1008 [] 2147483647 = true := (and_t.mp (and_t.mp ee14).2).2
theorem ee774 : and (smallC 136 71 360 1 true p518 [([], 4294967295)] PR518 1150 1012 0 U518 169 1712 131975 2438) (rightsC 71 360 PR397 1150 955 U397 140 2041 84 [([], 4294967295)]) = true := by decide +kernel
theorem s518 : smallC 136 71 360 1 true p518 [([], 4294967295)] PR518 1150 1012 0 U518 169 1712 131975 2438 = true := (and_t.mp ee774).1
theorem r397_0 : rightsC 71 360 PR397 1150 955 U397 140 2041 84 [([], 4294967295)] = true := (and_t.mp ee774).2
theorem ee1034 : and (smallC 136 71 360 1 true p512 [([], 4294967295)] PR512 1150 973 0 U512 119 1850 133607 1917) (gapC PR494 1150 1075 U494 537 303) = true := by decide +kernel
theorem s512 : smallC 136 71 360 1 true p512 [([], 4294967295)] PR512 1150 973 0 U512 119 1850 133607 1917 = true := (and_t.mp ee1034).1
theorem g494_537 : gapC PR494 1150 1075 U494 537 303 = true := (and_t.mp ee1034).2
theorem g177_0 : gapC PR177 1150 1024 U177 0 514 = true := by decide +kernel
theorem g611_396 : gapC PR611 1150 1149 U611 396 40 = true := by decide +kernel
theorem g215_372 : gapC PR215 1066 1065 U215 372 12 = true := by decide +kernel
end N7

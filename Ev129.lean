import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee273 : and (gapC PR303 1150 1149 U303 0 36) (leftC 71 PR168 1150 1007 U168 1007 [] 2147483647) = true := by decide +kernel
theorem g303_0 : gapC PR303 1150 1149 U303 0 36 = true := (and_t.mp ee273).1
theorem l168_0 : leftC 71 PR168 1150 1007 U168 1007 [] 2147483647 = true := (and_t.mp ee273).2
theorem ee636 : and (gapC PR612 1150 1224 U612 204 19) (gapC PR395 1090 1019 U395 753 87) = true := by decide +kernel
theorem g612_204 : gapC PR612 1150 1224 U612 204 19 = true := (and_t.mp ee636).1
theorem g395_753 : gapC PR395 1090 1019 U395 753 87 = true := (and_t.mp ee636).2
theorem ee775 : and (gapC PR168 1150 1007 U168 0 840) (rightsC 71 360 PR586 1150 1040 U586 161 2457 420 [([], 4294967295)]) = true := by decide +kernel
theorem g168_0 : gapC PR168 1150 1007 U168 0 840 = true := (and_t.mp ee775).1
theorem r586_0 : rightsC 71 360 PR586 1150 1040 U586 161 2457 420 [([], 4294967295)] = true := (and_t.mp ee775).2
theorem ee1115 : and (smallC 136 71 360 1 true p299 [([], 4294967295)] PR299 1150 937 0 U299 148 4088 129958 3230) (rightsC 71 360 PR610 1150 1149 U610 324 1383 1922 [([27, 29, 29], 3758096383)]) = true := by decide +kernel
theorem s299 : smallC 136 71 360 1 true p299 [([], 4294967295)] PR299 1150 937 0 U299 148 4088 129958 3230 = true := (and_t.mp ee1115).1
theorem r610_3 : rightsC 71 360 PR610 1150 1149 U610 324 1383 1922 [([27, 29, 29], 3758096383)] = true := (and_t.mp ee1115).2
theorem g97_0 : gapC PR97 1150 1149 U97 0 326 = true := by decide +kernel
end N7

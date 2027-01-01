import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee169 : and (gapC PR428 1150 1128 U428 0 420) (leftC 71 PR379 1150 1077 U379 1077 [] 2147483647) = true := by decide +kernel
theorem g428_0 : gapC PR428 1150 1128 U428 0 420 = true := (and_t.mp ee169).1
theorem l379_0 : leftC 71 PR379 1150 1077 U379 1077 [] 2147483647 = true := (and_t.mp ee169).2
theorem ee557 : and (gapC PR327 1150 1060 U327 428 412) (rightsC 71 360 PR570 1150 1149 U570 182 1006 1620 [([], 4294967295)]) = true := by decide +kernel
theorem g327_428 : gapC PR327 1150 1060 U327 428 412 = true := (and_t.mp ee557).1
theorem r570_0 : rightsC 71 360 PR570 1150 1149 U570 182 1006 1620 [([], 4294967295)] = true := (and_t.mp ee557).2
theorem ee810 : and (smallC 136 71 360 1 true p165 [([], 4294967295)] PR165 1150 1018 0 U165 98 1248 132332 2087) (rightsC 71 360 PR103 1150 968 U103 98 1905 1032 [([], 4294967295)]) = true := by decide +kernel
theorem s165 : smallC 136 71 360 1 true p165 [([], 4294967295)] PR165 1150 1018 0 U165 98 1248 132332 2087 = true := (and_t.mp ee810).1
theorem r103_0 : rightsC 71 360 PR103 1150 968 U103 98 1905 1032 [([], 4294967295)] = true := (and_t.mp ee810).2
theorem ee960 : and (gapC PR215 1066 1065 U215 368 4) (smallC 136 71 360 1 true p488 [([], 4294967295)] PR488 1150 883 0 U488 106 2172 128794 2040) = true := by decide +kernel
theorem g215_368 : gapC PR215 1066 1065 U215 368 4 = true := (and_t.mp ee960).1
theorem s488 : smallC 136 71 360 1 true p488 [([], 4294967295)] PR488 1150 883 0 U488 106 2172 128794 2040 = true := (and_t.mp ee960).2
theorem g220_0 : gapC PR220 1150 1126 U220 0 410 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee5 : and (gapC PR87 1150 1146 U87 215 206) (leftC 71 PR94 1150 1148 U94 1148 [] 2147483647) = true := by decide +kernel
theorem g87_215 : gapC PR87 1150 1146 U87 215 206 = true := (and_t.mp ee5).1
theorem l94_0 : leftC 71 PR94 1150 1148 U94 1148 [] 2147483647 = true := (and_t.mp ee5).2
theorem ee464 : and (gapC PR243 1150 1053 U243 367 473) (leftC 71 PR8 1066 990 U8 990 [] 2147483647) = true := by decide +kernel
theorem g243_367 : gapC PR243 1150 1053 U243 367 473 = true := (and_t.mp ee464).1
theorem l8_0 : leftC 71 PR8 1066 990 U8 990 [] 2147483647 = true := (and_t.mp ee464).2
theorem ee780 : and (gapC PR562 1150 1069 U562 497 343) (smallC 136 71 360 1 true p470 [([], 4294967295)] PR470 1150 771 0 U470 93 3924 123007 3115) = true := by decide +kernel
theorem g562_497 : gapC PR562 1150 1069 U562 497 343 = true := (and_t.mp ee780).1
theorem s470 : smallC 136 71 360 1 true p470 [([], 4294967295)] PR470 1150 771 0 U470 93 3924 123007 3115 = true := (and_t.mp ee780).2
theorem ee514 : and (gapC PR395 1090 1019 U395 0 270) (leftC 71 PR198 1150 1078 U198 1078 [] 2147483647) = true := by decide +kernel
theorem g395_0 : gapC PR395 1090 1019 U395 0 270 = true := (and_t.mp ee514).1
theorem l198_0 : leftC 71 PR198 1150 1078 U198 1078 [] 2147483647 = true := (and_t.mp ee514).2
theorem g469_0 : gapC PR469 1150 1038 U469 0 300 = true := by decide +kernel
end N7

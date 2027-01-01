import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee115 : and (gapC PR260 1150 1044 U260 0 629) (leftC 71 PR21 1150 1068 U21 1068 [] 2147483647) = true := by decide +kernel
theorem g260_0 : gapC PR260 1150 1044 U260 0 629 = true := (and_t.mp ee115).1
theorem l21_0 : leftC 71 PR21 1150 1068 U21 1068 [] 2147483647 = true := (and_t.mp ee115).2
theorem ee883 : and (rightsC 71 360 PR364 1150 1147 U364 182 1016 2652 [([29], 4294967295)]) (rightsC 71 360 PR285 1150 1115 U285 140 2063 1238 [([], 4294967295)]) = true := by decide +kernel
theorem r364_1 : rightsC 71 360 PR364 1150 1147 U364 182 1016 2652 [([29], 4294967295)] = true := (and_t.mp ee883).1
theorem r285_0 : rightsC 71 360 PR285 1150 1115 U285 140 2063 1238 [([], 4294967295)] = true := (and_t.mp ee883).2
theorem ee594 : and (gapC PR61 1150 1148 U61 269 43) (leftC 71 PR451 1150 1112 U451 1112 [] 2147483647) = true := by decide +kernel
theorem g61_269 : gapC PR61 1150 1148 U61 269 43 = true := (and_t.mp ee594).1
theorem l451_0 : leftC 71 PR451 1150 1112 U451 1112 [] 2147483647 = true := (and_t.mp ee594).2
theorem ee567 : and (gapC PR293 1090 1085 U293 0 84) (smallC 136 71 360 1 true p361 [([], 4294967295)] PR361 1150 799 0 U361 370 1961 97782 768) = true := by decide +kernel
theorem g293_0 : gapC PR293 1090 1085 U293 0 84 = true := (and_t.mp ee567).1
theorem s361 : smallC 136 71 360 1 true p361 [([], 4294967295)] PR361 1150 799 0 U361 370 1961 97782 768 = true := (and_t.mp ee567).2
theorem g135_246 : gapC PR135 1150 1149 U135 246 48 = true := by decide +kernel
end N7

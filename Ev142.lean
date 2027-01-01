import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee770 : and (gapC PR407 1150 941 U407 0 840) (leftC 71 PR318 1150 1129 U318 1129 [] 2147483647) = true := by decide +kernel
theorem g407_0 : gapC PR407 1150 941 U407 0 840 = true := (and_t.mp ee770).1
theorem l318_0 : leftC 71 PR318 1150 1129 U318 1129 [] 2147483647 = true := (and_t.mp ee770).2
theorem ee1104 : and (smallC 136 71 360 1 true p286 [([], 4294967295)] PR286 1150 1052 0 U286 169 894 131368 3085) (smallC 136 71 360 1 true p236 [([], 4294967295)] PR236 1150 915 0 U236 119 535 131754 3712) = true := by decide +kernel
theorem s286 : smallC 136 71 360 1 true p286 [([], 4294967295)] PR286 1150 1052 0 U286 169 894 131368 3085 = true := (and_t.mp ee1104).1
theorem s236 : smallC 136 71 360 1 true p236 [([], 4294967295)] PR236 1150 915 0 U236 119 535 131754 3712 = true := (and_t.mp ee1104).2
theorem ee933 : and (gapC PR612 1150 1224 U612 530 6) (rightsC 71 360 PR403 1150 1026 U403 190 1458 1944 [([], 4294967295)]) = true := by decide +kernel
theorem g612_530 : gapC PR612 1150 1224 U612 530 6 = true := (and_t.mp ee933).1
theorem r403_0 : rightsC 71 360 PR403 1150 1026 U403 190 1458 1944 [([], 4294967295)] = true := (and_t.mp ee933).2
theorem ee1024 : and (gapC PR272 1150 1091 U272 0 840) (gapC PR276 1150 1059 U276 496 344) = true := by decide +kernel
theorem g272_0 : gapC PR272 1150 1091 U272 0 840 = true := (and_t.mp ee1024).1
theorem g276_496 : gapC PR276 1150 1059 U276 496 344 = true := (and_t.mp ee1024).2
theorem r611_0 : rightsC 71 360 PR611 1150 1149 U611 182 1049 3974 [([29, 29], 4294967295)] = true := by decide +kernel
end N7

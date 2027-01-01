import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee472 : and (gapC PR242 1150 1134 U242 307 245) (gapC PR235 1150 1134 U235 806 34) = true := by decide +kernel
theorem g242_307 : gapC PR242 1150 1134 U242 307 245 = true := (and_t.mp ee472).1
theorem g235_806 : gapC PR235 1150 1134 U235 806 34 = true := (and_t.mp ee472).2
theorem ee501 : and (smallC 136 71 360 1 true p284 [([], 4294967295)] PR284 1150 1124 0 U284 119 726 133560 2115) (leftC 71 PR220 1150 1126 U220 1126 [] 2147483647) = true := by decide +kernel
theorem s284 : smallC 136 71 360 1 true p284 [([], 4294967295)] PR284 1150 1124 0 U284 119 726 133560 2115 = true := (and_t.mp ee501).1
theorem l220_0 : leftC 71 PR220 1150 1126 U220 1126 [] 2147483647 = true := (and_t.mp ee501).2
theorem ee525 : and (gapC PR211 1090 1082 U211 393 147) (leftC 71 PR270 1150 1059 U270 1059 [] 2147483647) = true := by decide +kernel
theorem g211_393 : gapC PR211 1090 1082 U211 393 147 = true := (and_t.mp ee525).1
theorem l270_0 : leftC 71 PR270 1150 1059 U270 1059 [] 2147483647 = true := (and_t.mp ee525).2
theorem ee1016 : and (gapC PR67 1150 1100 U67 504 336) (gapC PR147 1150 1042 U147 495 345) = true := by decide +kernel
theorem g67_504 : gapC PR67 1150 1100 U67 504 336 = true := (and_t.mp ee1016).1
theorem g147_495 : gapC PR147 1150 1042 U147 495 345 = true := (and_t.mp ee1016).2
theorem g109_0 : gapC PR109 1090 988 U109 0 378 = true := by decide +kernel
end N7

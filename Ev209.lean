import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee777 : and (gapC PR244 1150 1111 U244 0 840) (leftC 71 PR468 1150 1097 U468 1097 [] 2147483647) = true := by decide +kernel
theorem g244_0 : gapC PR244 1150 1111 U244 0 840 = true := (and_t.mp ee777).1
theorem l468_0 : leftC 71 PR468 1150 1097 U468 1097 [] 2147483647 = true := (and_t.mp ee777).2
theorem ee497 : and (gapC PR319 1150 1081 U319 0 264) (leftC 71 PR160 1150 1069 U160 1069 [] 2147483647) = true := by decide +kernel
theorem g319_0 : gapC PR319 1150 1081 U319 0 264 = true := (and_t.mp ee497).1
theorem l160_0 : leftC 71 PR160 1150 1069 U160 1069 [] 2147483647 = true := (and_t.mp ee497).2
theorem ee1102 : and (gapC PR52 1150 1149 U52 591 249) (smallC 136 71 360 1 true p536 [([], 4294967295)] PR536 1150 839 0 U536 169 266 131786 2454) = true := by decide +kernel
theorem g52_591 : gapC PR52 1150 1149 U52 591 249 = true := (and_t.mp ee1102).1
theorem s536 : smallC 136 71 360 1 true p536 [([], 4294967295)] PR536 1150 839 0 U536 169 266 131786 2454 = true := (and_t.mp ee1102).2
theorem ee1094 : and (smallC 136 71 360 1 true p476 [([], 4294967295)] PR476 1150 934 0 U476 119 648 132507 2978) (gapC PR612 1150 1224 U612 466 20) = true := by decide +kernel
theorem s476 : smallC 136 71 360 1 true p476 [([], 4294967295)] PR476 1150 934 0 U476 119 648 132507 2978 = true := (and_t.mp ee1094).1
theorem g612_466 : gapC PR612 1150 1224 U612 466 20 = true := (and_t.mp ee1094).2
theorem g228_0 : gapC PR228 1150 1025 U228 0 422 = true := by decide +kernel
end N7

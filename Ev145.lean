import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee64 : and (gapC PR219 1150 1069 U219 0 692) (leftC 71 PR356 1150 982 U356 982 [] 2147483647) = true := by decide +kernel
theorem g219_0 : gapC PR219 1150 1069 U219 0 692 = true := (and_t.mp ee64).1
theorem l356_0 : leftC 71 PR356 1150 982 U356 982 [] 2147483647 = true := (and_t.mp ee64).2
theorem ee418 : and (gapC PR222 1150 1122 U222 0 111) (smallC 136 71 360 1 true p37 [([], 4294967295)] PR37 1150 861 0 U37 368 3632 78213 849) = true := by decide +kernel
theorem g222_0 : gapC PR222 1150 1122 U222 0 111 = true := (and_t.mp ee418).1
theorem s37 : smallC 136 71 360 1 true p37 [([], 4294967295)] PR37 1150 861 0 U37 368 3632 78213 849 = true := (and_t.mp ee418).2
theorem ee693 : and (gapC PR601 1150 1102 U601 0 840) (leftC 71 PR523 1150 1087 U523 1087 [] 2147483647) = true := by decide +kernel
theorem g601_0 : gapC PR601 1150 1102 U601 0 840 = true := (and_t.mp ee693).1
theorem l523_0 : leftC 71 PR523 1150 1087 U523 1087 [] 2147483647 = true := (and_t.mp ee693).2
theorem ee772 : and (gapC PR319 1150 1081 U319 457 383) (rightsC 71 360 PR25 1150 1016 U25 140 1959 1862 [([], 4294967295)]) = true := by decide +kernel
theorem g319_457 : gapC PR319 1150 1081 U319 457 383 = true := (and_t.mp ee772).1
theorem r25_0 : rightsC 71 360 PR25 1150 1016 U25 140 1959 1862 [([], 4294967295)] = true := (and_t.mp ee772).2
theorem g363_396 : gapC PR363 1150 1149 U363 396 20 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee231 : and (gapC PR436 1150 1149 U436 60 108) (leftC 71 PR301 1150 1080 U301 1080 [] 2147483647) = true := by decide +kernel
theorem g436_60 : gapC PR436 1150 1149 U436 60 108 = true := (and_t.mp ee231).1
theorem l301_0 : leftC 71 PR301 1150 1080 U301 1080 [] 2147483647 = true := (and_t.mp ee231).2
theorem ee1080 : and (gapC PR215 1066 1065 U215 366 2) (gapC PR63 1150 1149 U63 469 371) = true := by decide +kernel
theorem g215_366 : gapC PR215 1066 1065 U215 366 2 = true := (and_t.mp ee1080).1
theorem g63_469 : gapC PR63 1150 1149 U63 469 371 = true := (and_t.mp ee1080).2
theorem ee474 : and (gapC PR313 1150 1149 U313 446 108) (leftC 71 PR170 1150 1147 U170 1147 [] 2147483647) = true := by decide +kernel
theorem g313_446 : gapC PR313 1150 1149 U313 446 108 = true := (and_t.mp ee474).1
theorem l170_0 : leftC 71 PR170 1150 1147 U170 1147 [] 2147483647 = true := (and_t.mp ee474).2
theorem ee1014 : and (rightsC 71 360 PR148 1150 1068 U148 98 2223 1056 [([], 4294967295)]) (smallC 136 71 360 1 true p526 [([], 4294967295)] PR526 1150 971 0 U526 135 86 126285 2337) = true := by decide +kernel
theorem r148_0 : rightsC 71 360 PR148 1150 1068 U148 98 2223 1056 [([], 4294967295)] = true := (and_t.mp ee1014).1
theorem s526 : smallC 136 71 360 1 true p526 [([], 4294967295)] PR526 1150 971 0 U526 135 86 126285 2337 = true := (and_t.mp ee1014).2
theorem g610_368 : gapC PR610 1150 1149 U610 368 22 = true := by decide +kernel
end N7

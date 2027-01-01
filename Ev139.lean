import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee547 : and (gapC PR610 1150 1149 U610 79 16) (leftC 71 PR522 1150 1040 U522 1040 [] 2147483647) = true := by decide +kernel
theorem g610_79 : gapC PR610 1150 1149 U610 79 16 = true := (and_t.mp ee547).1
theorem l522_0 : leftC 71 PR522 1150 1040 U522 1040 [] 2147483647 = true := (and_t.mp ee547).2
theorem ee759 : and (smallC 136 71 360 1 true p401 [([], 4294967295)] PR401 1150 1004 0 U401 140 327 134198 2507) (gapC PR417 1150 1095 U417 706 134) = true := by decide +kernel
theorem s401 : smallC 136 71 360 1 true p401 [([], 4294967295)] PR401 1150 1004 0 U401 140 327 134198 2507 = true := (and_t.mp ee759).1
theorem g417_706 : gapC PR417 1150 1095 U417 706 134 = true := (and_t.mp ee759).2
theorem ee492 : and (gapC PR570 1150 1149 U570 398 42) (leftC 71 PR447 1150 1054 U447 1054 [] 2147483647) = true := by decide +kernel
theorem g570_398 : gapC PR570 1150 1149 U570 398 42 = true := (and_t.mp ee492).1
theorem l447_0 : leftC 71 PR447 1150 1054 U447 1054 [] 2147483647 = true := (and_t.mp ee492).2
theorem ee1116 : and (gapC PR332 1150 1099 U332 543 297) (rightsC 71 360 PR9 1150 998 U9 161 3105 421 [([], 4160749567)]) = true := by decide +kernel
theorem g332_543 : gapC PR332 1150 1099 U332 543 297 = true := (and_t.mp ee1116).1
theorem r9_1 : rightsC 71 360 PR9 1150 998 U9 161 3105 421 [([], 4160749567)] = true := (and_t.mp ee1116).2
theorem g523_0 : gapC PR523 1150 1087 U523 0 265 = true := by decide +kernel
theorem s602 : smallC 136 71 360 1 true p602 [([], 4294967295)] PR602 1150 997 0 U602 161 421 135536 2312 = true := by decide +kernel
end N7

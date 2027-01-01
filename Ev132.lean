import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee415 : and (gapC PR438 1090 993 U438 0 302) (leftC 71 PR366 1150 1017 U366 1017 [] 2147483647) = true := by decide +kernel
theorem g438_0 : gapC PR438 1090 993 U438 0 302 = true := (and_t.mp ee415).1
theorem l366_0 : leftC 71 PR366 1150 1017 U366 1017 [] 2147483647 = true := (and_t.mp ee415).2
theorem ee857 : and (gapC PR363 1150 1149 U363 504 24) (gapC PR153 1150 1057 U153 558 282) = true := by decide +kernel
theorem g363_504 : gapC PR363 1150 1149 U363 504 24 = true := (and_t.mp ee857).1
theorem g153_558 : gapC PR153 1150 1057 U153 558 282 = true := (and_t.mp ee857).2
theorem ee947 : and (smallC 136 71 360 1 true p291 [([], 4294967295)] PR291 1150 1081 0 U291 169 3864 132160 2322) (rightsC 71 360 PR273 1150 1059 U273 111 2377 3276 [([], 4294967295)]) = true := by decide +kernel
theorem s291 : smallC 136 71 360 1 true p291 [([], 4294967295)] PR291 1150 1081 0 U291 169 3864 132160 2322 = true := (and_t.mp ee947).1
theorem r273_0 : rightsC 71 360 PR273 1150 1059 U273 111 2377 3276 [([], 4294967295)] = true := (and_t.mp ee947).2
theorem ee973 : and (gapC PR612 1150 1224 U612 65 13) (gapC PR462 1066 1063 U462 528 312) = true := by decide +kernel
theorem g612_65 : gapC PR612 1150 1224 U612 65 13 = true := (and_t.mp ee973).1
theorem g462_528 : gapC PR462 1066 1063 U462 528 312 = true := (and_t.mp ee973).2
theorem g78_0 : gapC PR78 1150 1147 U78 0 257 = true := by decide +kernel
end N7

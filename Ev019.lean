import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee45 : and (gapC PR473 1150 1021 U473 0 746) (and (headC 136 71 1 true p394 PR394 1150 1007 0 U394 119 492 133357 2201) (and (headC 136 71 1 true p395 PR395 1090 1019 0 U395 111 1718 128325 3495) (and (headC 136 71 1 true p397 PR397 1150 955 0 U397 140 84 134615 2041) (and (headC 136 71 1 true p399 PR399 1150 1148 0 U399 161 326 136272 1727) (and (headC 136 71 1 true p403 PR403 1150 1026 0 U403 190 1944 134119 1458) (and (headC 136 71 1 true p407 PR407 1150 941 0 U407 111 3036 136623 2319) (and (headC 136 71 1 true p413 PR413 1150 1012 0 U413 182 595 136868 2145) (and (headC 136 71 1 true p415 PR415 1150 1149 0 U415 182 1956 137674 1476) (and (headC 136 71 1 true p416 PR416 1150 1149 0 U416 111 2480 137709 1441) (and (headC 136 71 1 true p417 PR417 1150 1095 0 U417 140 494 134885 1911) (headC 136 71 1 true p419 PR419 1150 1133 0 U419 140 84 134849 1985))))))))))) = true := by decide +kernel
theorem g473_0 : gapC PR473 1150 1021 U473 0 746 = true := (and_t.mp ee45).1
theorem h394 : headC 136 71 1 true p394 PR394 1150 1007 0 U394 119 492 133357 2201 = true := (and_t.mp (and_t.mp ee45).2).1
theorem h395 : headC 136 71 1 true p395 PR395 1090 1019 0 U395 111 1718 128325 3495 = true := (and_t.mp (and_t.mp (and_t.mp ee45).2).2).1
theorem h397 : headC 136 71 1 true p397 PR397 1150 955 0 U397 140 84 134615 2041 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee45).2).2).2).1
theorem h399 : headC 136 71 1 true p399 PR399 1150 1148 0 U399 161 326 136272 1727 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee45).2).2).2).2).1
theorem h403 : headC 136 71 1 true p403 PR403 1150 1026 0 U403 190 1944 134119 1458 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee45).2).2).2).2).2).1
theorem h407 : headC 136 71 1 true p407 PR407 1150 941 0 U407 111 3036 136623 2319 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee45).2).2).2).2).2).2).1
theorem h413 : headC 136 71 1 true p413 PR413 1150 1012 0 U413 182 595 136868 2145 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee45).2).2).2).2).2).2).2).1
theorem h415 : headC 136 71 1 true p415 PR415 1150 1149 0 U415 182 1956 137674 1476 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee45).2).2).2).2).2).2).2).2).1
theorem h416 : headC 136 71 1 true p416 PR416 1150 1149 0 U416 111 2480 137709 1441 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee45).2).2).2).2).2).2).2).2).2).1
theorem h417 : headC 136 71 1 true p417 PR417 1150 1095 0 U417 140 494 134885 1911 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee45).2).2).2).2).2).2).2).2).2).2).1
theorem h419 : headC 136 71 1 true p419 PR419 1150 1133 0 U419 140 84 134849 1985 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee45).2).2).2).2).2).2).2).2).2).2).2
theorem ee628 : and (gapC PR560 1150 1149 U560 554 62) (gapC PR240 1150 1056 U240 684 156) = true := by decide +kernel
theorem g560_554 : gapC PR560 1150 1149 U560 554 62 = true := (and_t.mp ee628).1
theorem g240_684 : gapC PR240 1150 1056 U240 684 156 = true := (and_t.mp ee628).2
theorem ee1048 : and (gapP PR610 1150 1149 U610 78 1 [] 2147483647) (gapC PR256 1150 1085 U256 552 288) = true := by decide +kernel
theorem g610_78_1_0 : gapP PR610 1150 1149 U610 78 1 [] 2147483647 = true := (and_t.mp ee1048).1
theorem g256_552 : gapC PR256 1150 1085 U256 552 288 = true := (and_t.mp ee1048).2
theorem g61_548 : gapC PR61 1150 1148 U61 548 242 = true := by decide +kernel
theorem g364_392 : gapC PR364 1150 1147 U364 392 90 = true := by decide +kernel
end N7

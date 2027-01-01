import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee357 : and (gapC PR135 1150 1149 U135 326 87) (leftC 71 PR609 1150 1018 U609 1018 [] 2147483647) = true := by decide +kernel
theorem g135_326 : gapC PR135 1150 1149 U135 326 87 = true := (and_t.mp ee357).1
theorem l609_0 : leftC 71 PR609 1150 1018 U609 1018 [] 2147483647 = true := (and_t.mp ee357).2
theorem ee665 : and (gapC PR560 1150 1149 U560 510 20) (smallC 136 71 360 1 true p577 [([], 4294967295)] PR577 1150 805 0 U577 283 273 104453 1003) = true := by decide +kernel
theorem g560_510 : gapC PR560 1150 1149 U560 510 20 = true := (and_t.mp ee665).1
theorem s577 : smallC 136 71 360 1 true p577 [([], 4294967295)] PR577 1150 805 0 U577 283 273 104453 1003 = true := (and_t.mp ee665).2
theorem ee954 : and (gapR PR612 1150 1224 U612 254 62) (rightsC 71 360 PR92 1150 1062 U92 182 2774 3052 [([], 4294967295)]) = true := by decide +kernel
theorem g612_254 : gapR PR612 1150 1224 U612 254 62 = true := (and_t.mp ee954).1
theorem r92_0 : rightsC 71 360 PR92 1150 1062 U92 182 2774 3052 [([], 4294967295)] = true := (and_t.mp ee954).2
theorem ee993 : and (gapC PR182 1150 1107 U182 446 394) (rightsC 71 360 PR98 1150 1064 U98 98 1939 1032 [([], 4294967295)]) = true := by decide +kernel
theorem g182_446 : gapC PR182 1150 1107 U182 446 394 = true := (and_t.mp ee993).1
theorem r98_0 : rightsC 71 360 PR98 1150 1064 U98 98 1939 1032 [([], 4294967295)] = true := (and_t.mp ee993).2
theorem g57_0 : gapC PR57 1150 1106 U57 0 360 = true := by decide +kernel
end N7

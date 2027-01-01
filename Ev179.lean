import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee233 : and (gapC PR562 1150 1069 U562 0 264) (leftC 71 PR207 1150 983 U207 983 [] 2147483647) = true := by decide +kernel
theorem g562_0 : gapC PR562 1150 1069 U562 0 264 = true := (and_t.mp ee233).1
theorem l207_0 : leftC 71 PR207 1150 983 U207 983 [] 2147483647 = true := (and_t.mp ee233).2
theorem ee950 : and (smallC 136 71 360 1 true p367 [([], 4294967295)] PR367 1150 942 0 U367 135 87 126769 1824) (gapC PR612 1150 1224 U612 252 2) = true := by decide +kernel
theorem s367 : smallC 136 71 360 1 true p367 [([], 4294967295)] PR367 1150 942 0 U367 135 87 126769 1824 = true := (and_t.mp ee950).1
theorem g612_252 : gapC PR612 1150 1224 U612 252 2 = true := (and_t.mp ee950).2
theorem ee1005 : and (gapP PR612 1150 1224 U612 6 5 [] 2147483647) (gapR PR612 1150 1224 U612 32 59) = true := by decide +kernel
theorem g612_6_5_0 : gapP PR612 1150 1224 U612 6 5 [] 2147483647 = true := (and_t.mp ee1005).1
theorem g612_32 : gapR PR612 1150 1224 U612 32 59 = true := (and_t.mp ee1005).2
theorem ee971 : and (rightsC 71 360 PR239 1150 1123 U239 190 1912 986 [([], 3758096383)]) (gapC PR433 1150 1065 U433 526 314) = true := by decide +kernel
theorem r239_0 : rightsC 71 360 PR239 1150 1123 U239 190 1912 986 [([], 3758096383)] = true := (and_t.mp ee971).1
theorem g433_526 : gapC PR433 1150 1065 U433 526 314 = true := (and_t.mp ee971).2
theorem g215_636 : gapC PR215 1066 1065 U215 636 68 = true := by decide +kernel
end N7

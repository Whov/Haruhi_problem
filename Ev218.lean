import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee468 : and (gapC PR215 1066 1065 U215 566 70) (leftC 71 PR257 1150 1070 U257 1070 [] 2147483647) = true := by decide +kernel
theorem g215_566 : gapC PR215 1066 1065 U215 566 70 = true := (and_t.mp ee468).1
theorem l257_0 : leftC 71 PR257 1150 1070 U257 1070 [] 2147483647 = true := (and_t.mp ee468).2
theorem ee295 : and (gapC PR217 1150 1149 U217 120 48) (leftC 71 PR597 1150 1041 U597 1041 [] 2147483647) = true := by decide +kernel
theorem g217_120 : gapC PR217 1150 1149 U217 120 48 = true := (and_t.mp ee295).1
theorem l597_0 : leftC 71 PR597 1150 1041 U597 1041 [] 2147483647 = true := (and_t.mp ee295).2
theorem ee921 : and (gapC PR50 1150 1149 U50 420 420) (smallC 136 71 360 1 true p368 [([], 4294967295)] PR368 1150 840 0 U368 98 4965 131259 2982) = true := by decide +kernel
theorem g50_420 : gapC PR50 1150 1149 U50 420 420 = true := (and_t.mp ee921).1
theorem s368 : smallC 136 71 360 1 true p368 [([], 4294967295)] PR368 1150 840 0 U368 98 4965 131259 2982 = true := (and_t.mp ee921).2
theorem ee943 : and (smallC 136 71 360 1 true p567 [([], 4294967295)] PR567 1150 1020 0 U567 119 62 132376 3195) (smallC 136 71 360 1 true p555 [([], 4294967295)] PR555 1150 962 0 U555 169 965 130519 3844) = true := by decide +kernel
theorem s567 : smallC 136 71 360 1 true p567 [([], 4294967295)] PR567 1150 1020 0 U567 119 62 132376 3195 = true := (and_t.mp ee943).1
theorem s555 : smallC 136 71 360 1 true p555 [([], 4294967295)] PR555 1150 962 0 U555 169 965 130519 3844 = true := (and_t.mp ee943).2
theorem g607_166 : gapC PR607 1150 1108 U607 166 97 = true := by decide +kernel
end N7

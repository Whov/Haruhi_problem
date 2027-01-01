import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee36 : and (gapC PR339 1150 1031 U339 0 610) (and (headC 136 71 1 true p252 PR252 1150 1091 0 U252 111 1448 136564 2528) (and (headC 136 71 1 true p254 PR254 1150 1020 0 U254 169 391 132489 1932) (and (headC 136 71 1 true p256 PR256 1150 1085 0 U256 232 1874 135841 2095) (and (headC 136 71 1 true p257 PR257 1150 1070 0 U257 119 48 132562 3059) (and (headC 136 71 1 true p258 PR258 1150 1139 0 U258 140 1970 135035 1805) (and (headC 136 71 1 true p259 PR259 1150 1047 0 U259 190 390 133780 1818) (and (headC 136 71 1 true p260 PR260 1150 1044 0 U260 98 1134 132586 1859) (and (headC 136 71 1 true p261 PR261 1150 1026 0 U261 119 1116 134127 1450) (and (headC 136 71 1 true p262 PR262 1150 1007 0 U262 169 390 132659 1749) (and (headC 136 71 1 true p263 PR263 1150 1109 0 U263 119 1122 134146 1514) (headC 136 71 1 true p264 PR264 1150 1030 0 U264 169 391 132615 1816))))))))))) = true := by decide +kernel
theorem g339_0 : gapC PR339 1150 1031 U339 0 610 = true := (and_t.mp ee36).1
theorem h252 : headC 136 71 1 true p252 PR252 1150 1091 0 U252 111 1448 136564 2528 = true := (and_t.mp (and_t.mp ee36).2).1
theorem h254 : headC 136 71 1 true p254 PR254 1150 1020 0 U254 169 391 132489 1932 = true := (and_t.mp (and_t.mp (and_t.mp ee36).2).2).1
theorem h256 : headC 136 71 1 true p256 PR256 1150 1085 0 U256 232 1874 135841 2095 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee36).2).2).2).1
theorem h257 : headC 136 71 1 true p257 PR257 1150 1070 0 U257 119 48 132562 3059 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee36).2).2).2).2).1
theorem h258 : headC 136 71 1 true p258 PR258 1150 1139 0 U258 140 1970 135035 1805 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee36).2).2).2).2).2).1
theorem h259 : headC 136 71 1 true p259 PR259 1150 1047 0 U259 190 390 133780 1818 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee36).2).2).2).2).2).2).1
theorem h260 : headC 136 71 1 true p260 PR260 1150 1044 0 U260 98 1134 132586 1859 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee36).2).2).2).2).2).2).2).1
theorem h261 : headC 136 71 1 true p261 PR261 1150 1026 0 U261 119 1116 134127 1450 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee36).2).2).2).2).2).2).2).2).1
theorem h262 : headC 136 71 1 true p262 PR262 1150 1007 0 U262 169 390 132659 1749 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee36).2).2).2).2).2).2).2).2).2).1
theorem h263 : headC 136 71 1 true p263 PR263 1150 1109 0 U263 119 1122 134146 1514 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee36).2).2).2).2).2).2).2).2).2).2).1
theorem h264 : headC 136 71 1 true p264 PR264 1150 1030 0 U264 169 391 132615 1816 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee36).2).2).2).2).2).2).2).2).2).2).2
theorem ee912 : and (smallC 136 71 360 1 true p77 [([], 4294967295)] PR77 1150 1010 0 U77 119 1008 129449 6112) (smallC 136 71 360 1 true p569 [([], 4294967295)] PR569 1150 885 0 U569 140 63 133335 3251) = true := by decide +kernel
theorem s77 : smallC 136 71 360 1 true p77 [([], 4294967295)] PR77 1150 1010 0 U77 119 1008 129449 6112 = true := (and_t.mp ee912).1
theorem s569 : smallC 136 71 360 1 true p569 [([], 4294967295)] PR569 1150 885 0 U569 140 63 133335 3251 = true := (and_t.mp ee912).2
theorem ee620 : and (gapC PR124 1150 1146 U124 242 54) (gapP PR215 1066 1065 U215 152 4 [29, 29, 29, 27] 1610612735) = true := by decide +kernel
theorem g124_242 : gapC PR124 1150 1146 U124 242 54 = true := (and_t.mp ee620).1
theorem g215_152_4_4 : gapP PR215 1066 1065 U215 152 4 [29, 29, 29, 27] 1610612735 = true := (and_t.mp ee620).2
theorem g231_325 : gapC PR231 1150 1148 U231 325 350 = true := by decide +kernel
theorem g269_326 : gapC PR269 1150 1125 U269 326 514 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1138 : and (gapC PR608 1150 1034 U608 644 196) (and (rightsC 71 360 PR519 1150 1075 U519 111 2495 3206 [([], 4294967295)]) (and (rightsC 71 360 PR36 1150 981 U36 140 1505 1476 [([], 4294967295)]) (and (smallC 136 71 360 1 true p80 [([], 4294967295)] PR80 1150 880 0 U80 164 3174 123862 2369) (leftC 71 PR140 1066 1063 U140 1063 [] 2147483647)))) = true := by decide +kernel
theorem g608_644 : gapC PR608 1150 1034 U608 644 196 = true := (and_t.mp ee1138).1
theorem r519_0 : rightsC 71 360 PR519 1150 1075 U519 111 2495 3206 [([], 4294967295)] = true := (and_t.mp (and_t.mp ee1138).2).1
theorem r36_0 : rightsC 71 360 PR36 1150 981 U36 140 1505 1476 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp ee1138).2).2).1
theorem s80 : smallC 136 71 360 1 true p80 [([], 4294967295)] PR80 1150 880 0 U80 164 3174 123862 2369 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1138).2).2).2).1
theorem l140_0 : leftC 71 PR140 1066 1063 U140 1063 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1138).2).2).2).2
theorem ee652 : and (gapC PR166 1150 1147 U166 162 138) (leftC 71 PR44 1150 1095 U44 1095 [] 2147483647) = true := by decide +kernel
theorem g166_162 : gapC PR166 1150 1147 U166 162 138 = true := (and_t.mp ee652).1
theorem l44_0 : leftC 71 PR44 1150 1095 U44 1095 [] 2147483647 = true := (and_t.mp ee652).2
theorem ee984 : and (smallC 136 71 360 1 true p114 [([], 4294967295)] PR114 1150 946 0 U114 140 4874 133668 2979) (smallC 136 71 360 1 true p56 [([], 4294967295)] PR56 1150 916 0 U56 211 4690 131359 5258) = true := by decide +kernel
theorem s114 : smallC 136 71 360 1 true p114 [([], 4294967295)] PR114 1150 946 0 U114 140 4874 133668 2979 = true := (and_t.mp ee984).1
theorem s56 : smallC 136 71 360 1 true p56 [([], 4294967295)] PR56 1150 916 0 U56 211 4690 131359 5258 = true := (and_t.mp ee984).2
theorem g300_178 : gapC PR300 1150 1143 U300 178 139 = true := by decide +kernel
theorem g215_440 : gapC PR215 1066 1065 U215 440 35 = true := by decide +kernel
end N7

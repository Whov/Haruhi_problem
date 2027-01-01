import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee499 : and (gapC PR466 1150 1020 U466 0 398) (leftC 71 PR544 1150 1009 U544 1009 [] 2147483647) = true := by decide +kernel
theorem g466_0 : gapC PR466 1150 1020 U466 0 398 = true := (and_t.mp ee499).1
theorem l544_0 : leftC 71 PR544 1150 1009 U544 1009 [] 2147483647 = true := (and_t.mp ee499).2
theorem ee892 : and (rightsC 71 360 PR166 1150 1147 U166 111 2387 1638 [([], 4294967295)]) (gapC PR166 1150 1147 U166 731 109) = true := by decide +kernel
theorem r166_0 : rightsC 71 360 PR166 1150 1147 U166 111 2387 1638 [([], 4294967295)] = true := (and_t.mp ee892).1
theorem g166_731 : gapC PR166 1150 1147 U166 731 109 = true := (and_t.mp ee892).2
theorem ee923 : and (smallC 136 71 360 1 true p2 [([], 3623878655), ([27], 3758096383), ([27, 29], 3758096383), ([29], 3690987519)] PR2 1150 1108 0 U2 140 276 129787 7022) (smallC 136 71 360 1 true p396 [([], 4294967295)] PR396 1150 860 0 U396 177 1136 128210 2601) = true := by decide +kernel
theorem s2 : smallC 136 71 360 1 true p2 [([], 3623878655), ([27], 3758096383), ([27, 29], 3758096383), ([29], 3690987519)] PR2 1150 1108 0 U2 140 276 129787 7022 = true := (and_t.mp ee923).1
theorem s396 : smallC 136 71 360 1 true p396 [([], 4294967295)] PR396 1150 860 0 U396 177 1136 128210 2601 = true := (and_t.mp ee923).2
theorem ee649 : and (gapC PR610 1150 1149 U610 487 17) (leftC 71 PR205 1150 1147 U205 1147 [] 2147483647) = true := by decide +kernel
theorem g610_487 : gapC PR610 1150 1149 U610 487 17 = true := (and_t.mp ee649).1
theorem l205_0 : leftC 71 PR205 1150 1147 U205 1147 [] 2147483647 = true := (and_t.mp ee649).2
theorem g239_362 : gapC PR239 1150 1123 U239 362 172 = true := by decide +kernel
end N7

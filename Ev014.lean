import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee39 : and (gapC PR92 1150 1062 U92 0 350) (and (headC 136 71 1 true p283 PR283 1150 1147 0 U283 232 168 136278 1720) (and (headC 136 71 1 true p285 PR285 1150 1115 0 U285 140 1238 134753 2063) (and (headC 136 71 1 true p287 PR287 1150 1139 0 U287 111 4792 136402 2738) (and (headC 136 71 1 true p288 PR288 1150 1073 0 U288 111 1040 137297 1777) (and (headC 136 71 1 true p290 PR290 1150 1138 0 U290 232 890 135539 2450) (and (headC 136 71 1 true p293 PR293 1090 1085 0 U293 182 3318 130063 1823) (and (headC 136 71 1 true p294 PR294 1150 1129 0 U294 190 560 130660 5020) (and (headC 136 71 1 true p300 PR300 1150 1143 0 U300 111 1638 136732 2412) (and (headC 136 71 1 true p301 PR301 1150 1080 0 U301 119 1842 134085 1546) (and (headC 136 71 1 true p303 PR303 1150 1149 0 U303 253 288 137385 1765) (headC 136 71 1 true p305 PR305 1150 1129 0 U305 140 750 134929 1901))))))))))) = true := by decide +kernel
theorem g92_0 : gapC PR92 1150 1062 U92 0 350 = true := (and_t.mp ee39).1
theorem h283 : headC 136 71 1 true p283 PR283 1150 1147 0 U283 232 168 136278 1720 = true := (and_t.mp (and_t.mp ee39).2).1
theorem h285 : headC 136 71 1 true p285 PR285 1150 1115 0 U285 140 1238 134753 2063 = true := (and_t.mp (and_t.mp (and_t.mp ee39).2).2).1
theorem h287 : headC 136 71 1 true p287 PR287 1150 1139 0 U287 111 4792 136402 2738 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee39).2).2).2).1
theorem h288 : headC 136 71 1 true p288 PR288 1150 1073 0 U288 111 1040 137297 1777 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee39).2).2).2).2).1
theorem h290 : headC 136 71 1 true p290 PR290 1150 1138 0 U290 232 890 135539 2450 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee39).2).2).2).2).2).1
theorem h293 : headC 136 71 1 true p293 PR293 1090 1085 0 U293 182 3318 130063 1823 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee39).2).2).2).2).2).2).1
theorem h294 : headC 136 71 1 true p294 PR294 1150 1129 0 U294 190 560 130660 5020 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee39).2).2).2).2).2).2).2).1
theorem h300 : headC 136 71 1 true p300 PR300 1150 1143 0 U300 111 1638 136732 2412 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee39).2).2).2).2).2).2).2).2).1
theorem h301 : headC 136 71 1 true p301 PR301 1150 1080 0 U301 119 1842 134085 1546 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee39).2).2).2).2).2).2).2).2).2).1
theorem h303 : headC 136 71 1 true p303 PR303 1150 1149 0 U303 253 288 137385 1765 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee39).2).2).2).2).2).2).2).2).2).2).1
theorem h305 : headC 136 71 1 true p305 PR305 1150 1129 0 U305 140 750 134929 1901 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee39).2).2).2).2).2).2).2).2).2).2).2
theorem ee920 : and (smallC 136 71 360 1 true p406 [([], 4294967295)] PR406 1150 879 0 U406 227 1742 127713 1967) (gapC PR456 1150 1043 U456 538 302) = true := by decide +kernel
theorem s406 : smallC 136 71 360 1 true p406 [([], 4294967295)] PR406 1150 879 0 U406 227 1742 127713 1967 = true := (and_t.mp ee920).1
theorem g456_538 : gapC PR456 1150 1043 U456 538 302 = true := (and_t.mp ee920).2
theorem ee834 : and (gapC PR215 1066 1065 U215 434 6) (smallC 136 71 360 1 true p472 [([], 4294967295)] PR472 1150 860 0 U472 227 3988 124292 5369) = true := by decide +kernel
theorem g215_434 : gapC PR215 1066 1065 U215 434 6 = true := (and_t.mp ee834).1
theorem s472 : smallC 136 71 360 1 true p472 [([], 4294967295)] PR472 1150 860 0 U472 227 3988 124292 5369 = true := (and_t.mp ee834).2
theorem g199_371 : gapC PR199 1150 1118 U199 371 319 = true := by decide +kernel
theorem s493 : smallC 136 71 360 1 true p493 [([], 4294967295)] PR493 1150 1007 0 U493 169 1712 132278 2130 = true := by decide +kernel
end N7

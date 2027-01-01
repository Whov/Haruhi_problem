import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee25 : and (gapC PR265 1150 1002 U265 0 595) (and (headC 136 71 1 true p33 PR33 1150 1083 0 U33 253 318 137006 2078) (and (headC 136 71 1 true p34 PR34 1150 1147 0 U34 161 3254 136384 1614) (and (headC 136 71 1 true p36 PR36 1150 981 0 U36 140 1476 135177 1505) (and (headC 136 71 1 true p38 PR38 1150 1112 0 U38 161 1862 136619 1344) (and (headC 136 71 1 true p39 PR39 1150 1058 0 U39 111 3806 137000 2059) (and (headC 136 71 1 true p44 PR44 1150 1095 0 U44 182 4154 136885 2211) (and (headC 136 71 1 true p45 PR45 1150 1028 0 U45 140 1848 134492 2237) (and (headC 136 71 1 true p47 PR47 1150 957 0 U47 182 3774 136216 2742) (and (headC 136 71 1 true p48 PR48 1150 962 0 U48 140 24 134344 2319) (and (headC 136 71 1 true p50 PR50 1150 1149 0 U50 111 3084 136947 2203) (headC 136 71 1 true p51 PR51 1150 1149 0 U51 182 3768 136662 2488))))))))))) = true := by decide +kernel
theorem g265_0 : gapC PR265 1150 1002 U265 0 595 = true := (and_t.mp ee25).1
theorem h33 : headC 136 71 1 true p33 PR33 1150 1083 0 U33 253 318 137006 2078 = true := (and_t.mp (and_t.mp ee25).2).1
theorem h34 : headC 136 71 1 true p34 PR34 1150 1147 0 U34 161 3254 136384 1614 = true := (and_t.mp (and_t.mp (and_t.mp ee25).2).2).1
theorem h36 : headC 136 71 1 true p36 PR36 1150 981 0 U36 140 1476 135177 1505 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee25).2).2).2).1
theorem h38 : headC 136 71 1 true p38 PR38 1150 1112 0 U38 161 1862 136619 1344 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee25).2).2).2).2).1
theorem h39 : headC 136 71 1 true p39 PR39 1150 1058 0 U39 111 3806 137000 2059 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee25).2).2).2).2).2).1
theorem h44 : headC 136 71 1 true p44 PR44 1150 1095 0 U44 182 4154 136885 2211 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee25).2).2).2).2).2).2).1
theorem h45 : headC 136 71 1 true p45 PR45 1150 1028 0 U45 140 1848 134492 2237 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee25).2).2).2).2).2).2).2).1
theorem h47 : headC 136 71 1 true p47 PR47 1150 957 0 U47 182 3774 136216 2742 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee25).2).2).2).2).2).2).2).2).1
theorem h48 : headC 136 71 1 true p48 PR48 1150 962 0 U48 140 24 134344 2319 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee25).2).2).2).2).2).2).2).2).2).1
theorem h50 : headC 136 71 1 true p50 PR50 1150 1149 0 U50 111 3084 136947 2203 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee25).2).2).2).2).2).2).2).2).2).2).1
theorem h51 : headC 136 71 1 true p51 PR51 1150 1149 0 U51 182 3768 136662 2488 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee25).2).2).2).2).2).2).2).2).2).2).2
theorem ee689 : and (rightsC 71 360 PR303 1150 1149 U303 253 1765 288 [([27, 29], 4294967295)]) (leftC 71 PR246 982 981 U246 964 [] 2147483647) = true := by decide +kernel
theorem r303_1 : rightsC 71 360 PR303 1150 1149 U303 253 1765 288 [([27, 29], 4294967295)] = true := (and_t.mp ee689).1
theorem l246_0 : leftC 71 PR246 982 981 U246 964 [] 2147483647 = true := (and_t.mp ee689).2
theorem ee487 : and (gapC PR370 1150 1127 U370 0 290) (rightsC 71 360 PR183 1066 1033 U183 48 3153 2336 [([], 4294967295)]) = true := by decide +kernel
theorem g370_0 : gapC PR370 1150 1127 U370 0 290 = true := (and_t.mp ee487).1
theorem r183_0 : rightsC 71 360 PR183 1066 1033 U183 48 3153 2336 [([], 4294967295)] = true := (and_t.mp ee487).2
theorem g521_0 : gapC PR521 1150 1068 U521 0 814 = true := by decide +kernel
theorem g607_263 : gapC PR607 1150 1108 U607 263 129 = true := by decide +kernel
end N7

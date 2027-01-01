import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1160 : and (deadC 71 360 p952 U952 217 4289) (and (deadC 71 360 p726 U726 6 2762) (and (deadC 71 360 p988 U988 217 4289) (and (deadC 71 360 p1024 U1024 217 4289) (and (deadC 71 360 p861 U861 80 3460) (and (deadC 71 360 p659 U659 186 955) (and (deadC 71 360 p958 U958 114 4503) (and (deadC 71 360 p994 U994 114 4503) (and (deadC 71 360 p750 U750 27 2027) (and (deadC 71 360 p704 U704 115 1034) (and (deadC 71 360 p722 U722 115 1034) (deadC 71 360 p1052 U1052 35 447))))))))))) = true := by decide +kernel
theorem s952 : deadC 71 360 p952 U952 217 4289 = true := (and_t.mp ee1160).1
theorem s726 : deadC 71 360 p726 U726 6 2762 = true := (and_t.mp (and_t.mp ee1160).2).1
theorem s988 : deadC 71 360 p988 U988 217 4289 = true := (and_t.mp (and_t.mp (and_t.mp ee1160).2).2).1
theorem s1024 : deadC 71 360 p1024 U1024 217 4289 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1160).2).2).2).1
theorem s861 : deadC 71 360 p861 U861 80 3460 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1160).2).2).2).2).1
theorem s659 : deadC 71 360 p659 U659 186 955 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1160).2).2).2).2).2).1
theorem s958 : deadC 71 360 p958 U958 114 4503 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1160).2).2).2).2).2).2).1
theorem s994 : deadC 71 360 p994 U994 114 4503 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1160).2).2).2).2).2).2).2).1
theorem s750 : deadC 71 360 p750 U750 27 2027 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1160).2).2).2).2).2).2).2).2).1
theorem s704 : deadC 71 360 p704 U704 115 1034 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1160).2).2).2).2).2).2).2).2).2).1
theorem s722 : deadC 71 360 p722 U722 115 1034 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1160).2).2).2).2).2).2).2).2).2).2).1
theorem s1052 : deadC 71 360 p1052 U1052 35 447 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1160).2).2).2).2).2).2).2).2).2).2).2
theorem ee826 : and (gapC PR363 1150 1149 U363 678 162) (rightsC 71 360 PR167 1150 1037 U167 119 1495 1116 [([], 4294967295)]) = true := by decide +kernel
theorem g363_678 : gapC PR363 1150 1149 U363 678 162 = true := (and_t.mp ee826).1
theorem r167_0 : rightsC 71 360 PR167 1150 1037 U167 119 1495 1116 [([], 4294967295)] = true := (and_t.mp ee826).2
theorem ee762 : and (rightsC 71 360 PR467 1150 1149 U467 182 1207 1734 [([], 3749707775)]) (rightsC 71 360 PR72 1150 1033 U72 161 2631 3072 [([], 4294967295)]) = true := by decide +kernel
theorem r467_0 : rightsC 71 360 PR467 1150 1149 U467 182 1207 1734 [([], 3749707775)] = true := (and_t.mp ee762).1
theorem r72_0 : rightsC 71 360 PR72 1150 1033 U72 161 2631 3072 [([], 4294967295)] = true := (and_t.mp ee762).2
theorem g560_410 : gapC PR560 1150 1149 U560 410 24 = true := by decide +kernel
theorem g98_0 : gapC PR98 1150 1064 U98 0 840 = true := by decide +kernel
end N7

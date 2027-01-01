import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1135 : and (smallC 136 71 360 1 true p71 [([], 4294967295)] PR71 1150 850 0 U71 206 3182 125637 2864) (and (gapC PR61 1150 1148 U61 790 50) (and (rightsC 71 360 PR544 1150 1009 U544 140 1990 3974 [([], 4294967295)]) (rightsC 71 360 PR26 1150 1019 U26 140 1627 1476 [([], 4294967295)]))) = true := by decide +kernel
theorem s71 : smallC 136 71 360 1 true p71 [([], 4294967295)] PR71 1150 850 0 U71 206 3182 125637 2864 = true := (and_t.mp ee1135).1
theorem g61_790 : gapC PR61 1150 1148 U61 790 50 = true := (and_t.mp (and_t.mp ee1135).2).1
theorem r544_0 : rightsC 71 360 PR544 1150 1009 U544 140 1990 3974 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp ee1135).2).2).1
theorem r26_0 : rightsC 71 360 PR26 1150 1019 U26 140 1627 1476 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp ee1135).2).2).2
theorem ee723 : and (rightsC 71 360 PR149 1150 1148 U149 111 2303 1614 [([29], 4294967295)]) (rightsC 71 360 PR448 1150 1022 U448 119 1527 1842 [([], 4294967295)]) = true := by decide +kernel
theorem r149_0 : rightsC 71 360 PR149 1150 1148 U149 111 2303 1614 [([29], 4294967295)] = true := (and_t.mp ee723).1
theorem r448_0 : rightsC 71 360 PR448 1150 1022 U448 119 1527 1842 [([], 4294967295)] = true := (and_t.mp ee723).2
theorem ee796 : and (rightsC 71 360 PR229 1150 1082 U229 211 2215 1734 [([], 4294967295)]) (smallC 136 71 360 1 true p86 [([], 4294967295)] PR86 1150 867 0 U86 164 3174 123769 2449) = true := by decide +kernel
theorem r229_0 : rightsC 71 360 PR229 1150 1082 U229 211 2215 1734 [([], 4294967295)] = true := (and_t.mp ee796).1
theorem s86 : smallC 136 71 360 1 true p86 [([], 4294967295)] PR86 1150 867 0 U86 164 3174 123769 2449 = true := (and_t.mp ee796).2
theorem g34_0 : gapC PR34 1150 1147 U34 0 362 = true := by decide +kernel
theorem g290_132 : gapC PR290 1150 1138 U290 132 108 = true := by decide +kernel
theorem ee1186 : and (deadC 71 360 p658 U658 107 673) (and (deadC 71 360 p664 U664 95 3264) (and (deadC 71 360 p852 U852 44 472) (and (deadC 71 360 p854 U854 31 4786) (deadC 71 360 p915 U915 31 1784)))) = true := by decide +kernel
theorem s658 : deadC 71 360 p658 U658 107 673 = true := (and_t.mp ee1186).1
theorem s664 : deadC 71 360 p664 U664 95 3264 = true := (and_t.mp (and_t.mp ee1186).2).1
theorem s852 : deadC 71 360 p852 U852 44 472 = true := (and_t.mp (and_t.mp (and_t.mp ee1186).2).2).1
theorem s854 : deadC 71 360 p854 U854 31 4786 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1186).2).2).2).1
theorem s915 : deadC 71 360 p915 U915 31 1784 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1186).2).2).2).2
end N7

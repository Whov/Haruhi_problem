import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1158 : and (deadC 71 360 p967 U967 99 142) (and (deadC 71 360 p1003 U1003 99 142) (and (deadC 71 360 p886 U886 49 2579) (and (deadC 71 360 p930 U930 49 2579) (and (deadC 71 360 p618 U618 101 315) (and (deadC 71 360 p781 U781 22 4541) (and (deadC 71 360 p804 U804 22 4541) (and (deadC 71 360 p887 U887 99 142) (and (deadC 71 360 p931 U931 99 142) (and (deadC 71 360 p1051 U1051 27 4457) (and (deadC 71 360 p866 U866 180 2096) (deadC 71 360 p673 U673 19 4749))))))))))) = true := by decide +kernel
theorem s967 : deadC 71 360 p967 U967 99 142 = true := (and_t.mp ee1158).1
theorem s1003 : deadC 71 360 p1003 U1003 99 142 = true := (and_t.mp (and_t.mp ee1158).2).1
theorem s886 : deadC 71 360 p886 U886 49 2579 = true := (and_t.mp (and_t.mp (and_t.mp ee1158).2).2).1
theorem s930 : deadC 71 360 p930 U930 49 2579 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1158).2).2).2).1
theorem s618 : deadC 71 360 p618 U618 101 315 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1158).2).2).2).2).1
theorem s781 : deadC 71 360 p781 U781 22 4541 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1158).2).2).2).2).2).1
theorem s804 : deadC 71 360 p804 U804 22 4541 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1158).2).2).2).2).2).2).1
theorem s887 : deadC 71 360 p887 U887 99 142 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1158).2).2).2).2).2).2).2).1
theorem s931 : deadC 71 360 p931 U931 99 142 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1158).2).2).2).2).2).2).2).2).1
theorem s1051 : deadC 71 360 p1051 U1051 27 4457 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1158).2).2).2).2).2).2).2).2).2).1
theorem s866 : deadC 71 360 p866 U866 180 2096 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1158).2).2).2).2).2).2).2).2).2).2).1
theorem s673 : deadC 71 360 p673 U673 19 4749 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1158).2).2).2).2).2).2).2).2).2).2).2
theorem ee1028 : and (gapC PR259 1150 1047 U259 398 442) (smallC 136 71 360 1 true p193 [([], 4294967295)] PR193 1150 904 0 U193 119 49 131093 4362) = true := by decide +kernel
theorem g259_398 : gapC PR259 1150 1047 U259 398 442 = true := (and_t.mp ee1028).1
theorem s193 : smallC 136 71 360 1 true p193 [([], 4294967295)] PR193 1150 904 0 U193 119 49 131093 4362 = true := (and_t.mp ee1028).2
theorem ee805 : and (rightsC 71 360 PR300 1150 1143 U300 111 2412 1638 [([29, 29], 4160749567), ([], 3758096383), ([29], 3758096383)]) (rightsC 71 360 PR436 1150 1149 U436 232 1824 1130 [([], 4294967295)]) = true := by decide +kernel
theorem r300_0 : rightsC 71 360 PR300 1150 1143 U300 111 2412 1638 [([29, 29], 4160749567), ([], 3758096383), ([29], 3758096383)] = true := (and_t.mp ee805).1
theorem r436_0 : rightsC 71 360 PR436 1150 1149 U436 232 1824 1130 [([], 4294967295)] = true := (and_t.mp ee805).2
theorem g336_408 : gapC PR336 1150 1146 U336 408 332 = true := by decide +kernel
theorem g581_152 : gapC PR581 1150 1102 U581 152 138 = true := by decide +kernel
end N7

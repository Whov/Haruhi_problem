import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee26 : and (gapC PR524 1150 1100 U524 0 396) (and (headC 136 71 1 true p52 PR52 1150 1149 0 U52 140 1970 135504 1346) (and (headC 136 71 1 true p53 PR53 1150 1143 0 U53 161 1584 135950 2044) (and (headC 136 71 1 true p57 PR57 1150 1106 0 U57 182 32 136611 2496) (and (headC 136 71 1 true p61 PR61 1150 1148 0 U61 232 1686 136456 1543) (and (headC 136 71 1 true p63 PR63 1150 1149 0 U63 140 1584 134695 2155) (and (headC 136 71 1 true p66 PR66 1150 1068 0 U66 111 3084 137010 2059) (and (headC 136 71 1 true p67 PR67 1150 1100 0 U67 182 3048 136898 2203) (and (headC 136 71 1 true p69 PR69 1090 986 0 U69 182 32 129421 2366) (and (headC 136 71 1 true p72 PR72 1150 1033 0 U72 161 3072 135253 2631) (and (headC 136 71 1 true p75 PR75 1150 1149 0 U75 111 1638 136601 2549) (headC 136 71 1 true p78 PR78 1150 1147 0 U78 182 3770 134131 5017))))))))))) = true := by decide +kernel
theorem g524_0 : gapC PR524 1150 1100 U524 0 396 = true := (and_t.mp ee26).1
theorem h52 : headC 136 71 1 true p52 PR52 1150 1149 0 U52 140 1970 135504 1346 = true := (and_t.mp (and_t.mp ee26).2).1
theorem h53 : headC 136 71 1 true p53 PR53 1150 1143 0 U53 161 1584 135950 2044 = true := (and_t.mp (and_t.mp (and_t.mp ee26).2).2).1
theorem h57 : headC 136 71 1 true p57 PR57 1150 1106 0 U57 182 32 136611 2496 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee26).2).2).2).1
theorem h61 : headC 136 71 1 true p61 PR61 1150 1148 0 U61 232 1686 136456 1543 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee26).2).2).2).2).1
theorem h63 : headC 136 71 1 true p63 PR63 1150 1149 0 U63 140 1584 134695 2155 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee26).2).2).2).2).2).1
theorem h66 : headC 136 71 1 true p66 PR66 1150 1068 0 U66 111 3084 137010 2059 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee26).2).2).2).2).2).2).1
theorem h67 : headC 136 71 1 true p67 PR67 1150 1100 0 U67 182 3048 136898 2203 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee26).2).2).2).2).2).2).2).1
theorem h69 : headC 136 71 1 true p69 PR69 1090 986 0 U69 182 32 129421 2366 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee26).2).2).2).2).2).2).2).2).1
theorem h72 : headC 136 71 1 true p72 PR72 1150 1033 0 U72 161 3072 135253 2631 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee26).2).2).2).2).2).2).2).2).2).1
theorem h75 : headC 136 71 1 true p75 PR75 1150 1149 0 U75 111 1638 136601 2549 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee26).2).2).2).2).2).2).2).2).2).2).1
theorem h78 : headC 136 71 1 true p78 PR78 1150 1147 0 U78 182 3770 134131 5017 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee26).2).2).2).2).2).2).2).2).2).2).2
theorem ee653 : and (gapC PR101 1150 1043 U101 0 840) (leftC 71 PR513 1150 1078 U513 1078 [] 2147483647) = true := by decide +kernel
theorem g101_0 : gapC PR101 1150 1043 U101 0 840 = true := (and_t.mp ee653).1
theorem l513_0 : leftC 71 PR513 1150 1078 U513 1078 [] 2147483647 = true := (and_t.mp ee653).2
theorem ee989 : and (rightsC 71 360 PR362 982 944 U362 90 2531 1764 [([29, 29], 3758096383), ([], 3758096383)]) (gapC PR316 1150 1001 U316 496 344) = true := by decide +kernel
theorem r362_1 : rightsC 71 360 PR362 982 944 U362 90 2531 1764 [([29, 29], 3758096383), ([], 3758096383)] = true := (and_t.mp ee989).1
theorem g316_496 : gapC PR316 1150 1001 U316 496 344 = true := (and_t.mp ee989).2
theorem g603_0 : gapC PR603 1066 952 U603 0 750 = true := by decide +kernel
theorem g363_84 : gapC PR363 1150 1149 U363 84 50 = true := by decide +kernel
end N7

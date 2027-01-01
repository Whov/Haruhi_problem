import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee22 : and (gapC PR276 1150 1059 U276 0 496) (and (leftC 71 PR147 1150 1042 U147 1042 [] 2147483647) (and (leftC 71 PR148 1150 1068 U148 1068 [] 2147483647) (and (leftC 71 PR156 1150 1005 U156 1005 [] 2147483647) (and (leftC 71 PR166 1150 1147 U166 1147 [] 2147483647) (and (gapP PR215 1066 1065 U215 152 4 [29] 1610612735) (leftC 71 PR216 1150 1011 U216 1011 [] 2147483647)))))) = true := by decide +kernel
theorem g276_0 : gapC PR276 1150 1059 U276 0 496 = true := (and_t.mp ee22).1
theorem l147_0 : leftC 71 PR147 1150 1042 U147 1042 [] 2147483647 = true := (and_t.mp (and_t.mp ee22).2).1
theorem l148_0 : leftC 71 PR148 1150 1068 U148 1068 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp ee22).2).2).1
theorem l156_0 : leftC 71 PR156 1150 1005 U156 1005 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee22).2).2).2).1
theorem l166_0 : leftC 71 PR166 1150 1147 U166 1147 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee22).2).2).2).2).1
theorem g215_152_4_1 : gapP PR215 1066 1065 U215 152 4 [29] 1610612735 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee22).2).2).2).2).2).1
theorem l216_0 : leftC 71 PR216 1150 1011 U216 1011 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee22).2).2).2).2).2).2
theorem ee727 : and (gapC PR33 1150 1083 U33 477 363) (gapC PR87 1150 1146 U87 795 45) = true := by decide +kernel
theorem g33_477 : gapC PR33 1150 1083 U33 477 363 = true := (and_t.mp ee727).1
theorem g87_795 : gapC PR87 1150 1146 U87 795 45 = true := (and_t.mp ee727).2
theorem ee1066 : and (rightsC 71 360 PR319 1150 1081 U319 211 1473 2664 [([], 4294967295)]) (rightsC 71 360 PR140 1066 1063 U140 135 3241 3650 [([], 4160749567)]) = true := by decide +kernel
theorem r319_0 : rightsC 71 360 PR319 1150 1081 U319 211 1473 2664 [([], 4294967295)] = true := (and_t.mp ee1066).1
theorem r140_0 : rightsC 71 360 PR140 1066 1063 U140 135 3241 3650 [([], 4160749567)] = true := (and_t.mp ee1066).2
theorem g171_0 : gapC PR171 1150 1072 U171 0 530 = true := by decide +kernel
theorem g252_302 : gapC PR252 1150 1091 U252 302 234 = true := by decide +kernel
end N7

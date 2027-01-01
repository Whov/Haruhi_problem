import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1143 : and (leftC 71 PR485 1066 971 U485 971 [] 2147483647) (and (rightsC 71 360 PR264 1150 1030 U264 169 1816 391 [([], 4294967295)]) (and (gapC PR339 1150 1031 U339 610 230) (and (gapC PR167 1150 1037 U167 574 266) (and (leftC 71 PR222 1150 1122 U222 1122 [] 2147483647) (rightsC 71 360 PR603 1066 952 U603 161 1826 667 [([], 4294967295)]))))) = true := by decide +kernel
theorem l485_0 : leftC 71 PR485 1066 971 U485 971 [] 2147483647 = true := (and_t.mp ee1143).1
theorem r264_0 : rightsC 71 360 PR264 1150 1030 U264 169 1816 391 [([], 4294967295)] = true := (and_t.mp (and_t.mp ee1143).2).1
theorem g339_610 : gapC PR339 1150 1031 U339 610 230 = true := (and_t.mp (and_t.mp (and_t.mp ee1143).2).2).1
theorem g167_574 : gapC PR167 1150 1037 U167 574 266 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1143).2).2).2).1
theorem l222_0 : leftC 71 PR222 1150 1122 U222 1122 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1143).2).2).2).2).1
theorem r603_0 : rightsC 71 360 PR603 1066 952 U603 161 1826 667 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1143).2).2).2).2).2
theorem ee590 : and (gapC PR560 1150 1149 U560 60 20) (leftC 71 PR274 1150 1115 U274 1115 [] 2147483647) = true := by decide +kernel
theorem g560_60 : gapC PR560 1150 1149 U560 60 20 = true := (and_t.mp ee590).1
theorem l274_0 : leftC 71 PR274 1150 1115 U274 1115 [] 2147483647 = true := (and_t.mp ee590).2
theorem ee882 : and (rightsC 71 360 PR246 982 981 U246 169 3909 3972 [([29], 4294967295)]) (rightsC 71 360 PR583 1150 1007 U583 190 2250 1160 [([], 4294967295)]) = true := by decide +kernel
theorem r246_1 : rightsC 71 360 PR246 982 981 U246 169 3909 3972 [([29], 4294967295)] = true := (and_t.mp ee882).1
theorem r583_0 : rightsC 71 360 PR583 1150 1007 U583 190 2250 1160 [([], 4294967295)] = true := (and_t.mp ee882).2
theorem g166_0 : gapC PR166 1150 1147 U166 0 162 = true := by decide +kernel
theorem g507_0 : gapC PR507 1150 1058 U507 0 264 = true := by decide +kernel
end N7

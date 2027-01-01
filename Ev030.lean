import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee23 : and (gapC PR135 1150 1149 U135 595 195) (and (leftC 71 PR245 1150 1139 U245 1139 [] 2147483647) (and (leftC 71 PR258 1150 1139 U258 1139 [] 2147483647) (and (leftC 71 PR269 1150 1125 U269 1125 [] 2147483647) (and (leftC 71 PR282 1150 1115 U282 1115 [] 2147483647) (and (leftC 71 PR300 1150 1143 U300 1143 [] 2147483647) (and (leftC 71 PR336 1150 1146 U336 1146 [] 2147483647) (headC 136 71 1 true p8 PR8 1066 990 0 U8 161 156 126117 1728))))))) = true := by decide +kernel
theorem g135_595 : gapC PR135 1150 1149 U135 595 195 = true := (and_t.mp ee23).1
theorem l245_0 : leftC 71 PR245 1150 1139 U245 1139 [] 2147483647 = true := (and_t.mp (and_t.mp ee23).2).1
theorem l258_0 : leftC 71 PR258 1150 1139 U258 1139 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp ee23).2).2).1
theorem l269_0 : leftC 71 PR269 1150 1125 U269 1125 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee23).2).2).2).1
theorem l282_0 : leftC 71 PR282 1150 1115 U282 1115 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee23).2).2).2).2).1
theorem l300_0 : leftC 71 PR300 1150 1143 U300 1143 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee23).2).2).2).2).2).1
theorem l336_0 : leftC 71 PR336 1150 1146 U336 1146 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee23).2).2).2).2).2).2).1
theorem h8 : headC 136 71 1 true p8 PR8 1066 990 0 U8 161 156 126117 1728 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee23).2).2).2).2).2).2).2
theorem ee1049 : and (gapC PR215 1066 1065 U215 150 2) (rightsC 71 360 PR370 1150 1127 U370 161 1766 804 [([], 4294967295)]) = true := by decide +kernel
theorem g215_150 : gapC PR215 1066 1065 U215 150 2 = true := (and_t.mp ee1049).1
theorem r370_0 : rightsC 71 360 PR370 1150 1127 U370 161 1766 804 [([], 4294967295)] = true := (and_t.mp ee1049).2
theorem ee1070 : and (gapC PR215 1066 1065 U215 153 15) (gapC PR438 1090 993 U438 543 297) = true := by decide +kernel
theorem g215_153 : gapC PR215 1066 1065 U215 153 15 = true := (and_t.mp ee1070).1
theorem g438_543 : gapC PR438 1090 993 U438 543 297 = true := (and_t.mp ee1070).2
theorem g216_0 : gapC PR216 1150 1011 U216 0 785 = true := by decide +kernel
theorem s178 : smallC 136 71 360 1 true p178 [([], 4160749567), ([27], 3758096383), ([27, 29], 3758096383), ([27, 29, 29], 3758096383)] PR178 1150 1056 0 U178 119 1182 131909 3698 = true := by decide +kernel
end N7

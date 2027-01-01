import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee986 : and (smallC 136 71 360 1 true p478 [([], 4294967295)] PR478 1150 918 0 U478 119 528 133123 2346) (smallC 136 71 360 1 true p423 [([], 4294967295)] PR423 1150 989 0 U423 119 1154 131506 4034) = true := by decide +kernel
theorem s478 : smallC 136 71 360 1 true p478 [([], 4294967295)] PR478 1150 918 0 U478 119 528 133123 2346 = true := (and_t.mp ee986).1
theorem s423 : smallC 136 71 360 1 true p423 [([], 4294967295)] PR423 1150 989 0 U423 119 1154 131506 4034 = true := (and_t.mp ee986).2
theorem ee885 : and (smallC 136 71 360 1 true p343 [([], 4160749567), ([27], 3758096383)] PR343 1150 958 0 U343 211 1278 133600 3059) (gapC PR500 1150 1002 U500 545 295) = true := by decide +kernel
theorem s343 : smallC 136 71 360 1 true p343 [([], 4160749567), ([27], 3758096383)] PR343 1150 958 0 U343 211 1278 133600 3059 = true := (and_t.mp ee885).1
theorem g500_545 : gapC PR500 1150 1002 U500 545 295 = true := (and_t.mp ee885).2
theorem ee681 : and (rightsC 71 360 PR215 1066 1065 U215 324 1335 386 [([27, 29, 29, 27], 4294967295), ([27, 29], 3758096383), ([26, 29], 3758096383)]) (smallC 136 71 360 1 true p459 [([], 4294967295)] PR459 1150 1032 0 U459 125 4158 110150 2433) = true := by decide +kernel
theorem r215_0 : rightsC 71 360 PR215 1066 1065 U215 324 1335 386 [([27, 29, 29, 27], 4294967295), ([27, 29], 3758096383), ([26, 29], 3758096383)] = true := (and_t.mp ee681).1
theorem s459 : smallC 136 71 360 1 true p459 [([], 4294967295)] PR459 1150 1032 0 U459 125 4158 110150 2433 = true := (and_t.mp ee681).2
theorem ee1105 : and (rightsC 71 360 PR513 1150 1078 U513 111 1815 1284 [([], 4294967295)]) (smallC 136 71 360 1 true p107 [([], 4294967295)] PR107 982 859 0 U107 48 1135 112650 3104) = true := by decide +kernel
theorem r513_0 : rightsC 71 360 PR513 1150 1078 U513 111 1815 1284 [([], 4294967295)] = true := (and_t.mp ee1105).1
theorem s107 : smallC 136 71 360 1 true p107 [([], 4294967295)] PR107 982 859 0 U107 48 1135 112650 3104 = true := (and_t.mp ee1105).2
theorem g252_0 : gapC PR252 1150 1091 U252 0 302 = true := by decide +kernel
end N7

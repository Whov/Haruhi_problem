import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee27 : and (gapC PR100 1150 1108 U100 0 425) (and (headC 136 71 1 true p81 PR81 1066 1064 0 U81 182 3768 126532 2453) (and (headC 136 71 1 true p82 PR82 1150 1148 0 U82 140 1584 134838 2011) (and (headC 136 71 1 true p84 PR84 1150 1143 0 U84 182 3770 134228 4916) (and (headC 136 71 1 true p87 PR87 1150 1146 0 U87 182 3770 134404 4743) (and (headC 136 71 1 true p92 PR92 1150 1062 0 U92 182 3052 136289 2774) (and (headC 136 71 1 true p94 PR94 1150 1148 0 U94 111 1614 137011 2138) (and (headC 136 71 1 true p96 PR96 1150 1075 0 U96 211 3968 134276 2500) (and (headC 136 71 1 true p97 PR97 1150 1149 0 U97 182 3050 136757 2393) (and (headC 136 71 1 true p98 PR98 1150 1064 0 U98 98 1032 132526 1939) (and (headC 136 71 1 true p100 PR100 1150 1108 0 U100 182 3048 136395 2714) (headC 136 71 1 true p101 PR101 1150 1043 0 U101 190 1694 133256 2338))))))))))) = true := by decide +kernel
theorem g100_0 : gapC PR100 1150 1108 U100 0 425 = true := (and_t.mp ee27).1
theorem h81 : headC 136 71 1 true p81 PR81 1066 1064 0 U81 182 3768 126532 2453 = true := (and_t.mp (and_t.mp ee27).2).1
theorem h82 : headC 136 71 1 true p82 PR82 1150 1148 0 U82 140 1584 134838 2011 = true := (and_t.mp (and_t.mp (and_t.mp ee27).2).2).1
theorem h84 : headC 136 71 1 true p84 PR84 1150 1143 0 U84 182 3770 134228 4916 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee27).2).2).2).1
theorem h87 : headC 136 71 1 true p87 PR87 1150 1146 0 U87 182 3770 134404 4743 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee27).2).2).2).2).1
theorem h92 : headC 136 71 1 true p92 PR92 1150 1062 0 U92 182 3052 136289 2774 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee27).2).2).2).2).2).1
theorem h94 : headC 136 71 1 true p94 PR94 1150 1148 0 U94 111 1614 137011 2138 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee27).2).2).2).2).2).2).1
theorem h96 : headC 136 71 1 true p96 PR96 1150 1075 0 U96 211 3968 134276 2500 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee27).2).2).2).2).2).2).2).1
theorem h97 : headC 136 71 1 true p97 PR97 1150 1149 0 U97 182 3050 136757 2393 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee27).2).2).2).2).2).2).2).2).1
theorem h98 : headC 136 71 1 true p98 PR98 1150 1064 0 U98 98 1032 132526 1939 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee27).2).2).2).2).2).2).2).2).2).1
theorem h100 : headC 136 71 1 true p100 PR100 1150 1108 0 U100 182 3048 136395 2714 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee27).2).2).2).2).2).2).2).2).2).2).1
theorem h101 : headC 136 71 1 true p101 PR101 1150 1043 0 U101 190 1694 133256 2338 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee27).2).2).2).2).2).2).2).2).2).2).2
theorem ee466 : and (gapC PR246 982 981 U246 300 507) (leftC 71 PR263 1150 1109 U263 1109 [] 2147483647) = true := by decide +kernel
theorem g246_300 : gapC PR246 982 981 U246 300 507 = true := (and_t.mp ee466).1
theorem l263_0 : leftC 71 PR263 1150 1109 U263 1109 [] 2147483647 = true := (and_t.mp ee466).2
theorem ee655 : and (gapC PR38 1150 1112 U38 512 328) (leftC 71 PR252 1150 1091 U252 1091 [] 2147483647) = true := by decide +kernel
theorem g38_512 : gapC PR38 1150 1112 U38 512 328 = true := (and_t.mp ee655).1
theorem l252_0 : leftC 71 PR252 1150 1091 U252 1091 [] 2147483647 = true := (and_t.mp ee655).2
theorem g562_264 : gapC PR562 1150 1069 U562 264 233 = true := by decide +kernel
theorem g303_180 : gapC PR303 1150 1149 U303 180 61 = true := by decide +kernel
end N7

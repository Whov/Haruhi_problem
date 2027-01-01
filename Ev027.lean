import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee55 : and (gapC PR248 1150 1074 U248 286 273) (and (headC 136 71 1 true p588 PR588 1150 1010 11 U588 182 3319 136920 2102) (and (headC 136 71 1 true p594 PR594 1150 1042 0 U594 161 420 135269 2624) (and (headC 136 71 1 true p595 PR595 1150 981 0 U595 161 156 135962 1870) (and (headC 136 71 1 true p596 PR596 1150 1053 0 U596 161 667 135718 2186) (and (headC 136 71 1 true p597 PR597 1150 1041 0 U597 161 420 135368 2524) (and (headC 136 71 1 true p599 PR599 1150 1144 0 U599 111 1638 136829 2316) (and (headC 136 71 1 true p600 PR600 1150 991 0 U600 182 421 137015 1977) (and (headC 136 71 1 true p601 PR601 1150 1102 0 U601 111 4314 136617 2486) (and (headC 136 71 1 true p603 PR603 1066 952 0 U603 161 667 125981 1826) (and (headC 136 71 1 true p607 PR607 1150 1108 0 U607 182 3300 137428 1681) (headC 136 71 1 true p608 PR608 1150 1034 0 U608 111 1136 136916 2119))))))))))) = true := by decide +kernel
theorem g248_286 : gapC PR248 1150 1074 U248 286 273 = true := (and_t.mp ee55).1
theorem h588 : headC 136 71 1 true p588 PR588 1150 1010 11 U588 182 3319 136920 2102 = true := (and_t.mp (and_t.mp ee55).2).1
theorem h594 : headC 136 71 1 true p594 PR594 1150 1042 0 U594 161 420 135269 2624 = true := (and_t.mp (and_t.mp (and_t.mp ee55).2).2).1
theorem h595 : headC 136 71 1 true p595 PR595 1150 981 0 U595 161 156 135962 1870 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee55).2).2).2).1
theorem h596 : headC 136 71 1 true p596 PR596 1150 1053 0 U596 161 667 135718 2186 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee55).2).2).2).2).1
theorem h597 : headC 136 71 1 true p597 PR597 1150 1041 0 U597 161 420 135368 2524 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee55).2).2).2).2).2).1
theorem h599 : headC 136 71 1 true p599 PR599 1150 1144 0 U599 111 1638 136829 2316 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee55).2).2).2).2).2).2).1
theorem h600 : headC 136 71 1 true p600 PR600 1150 991 0 U600 182 421 137015 1977 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee55).2).2).2).2).2).2).2).1
theorem h601 : headC 136 71 1 true p601 PR601 1150 1102 0 U601 111 4314 136617 2486 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee55).2).2).2).2).2).2).2).2).1
theorem h603 : headC 136 71 1 true p603 PR603 1066 952 0 U603 161 667 125981 1826 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee55).2).2).2).2).2).2).2).2).2).1
theorem h607 : headC 136 71 1 true p607 PR607 1150 1108 0 U607 182 3300 137428 1681 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee55).2).2).2).2).2).2).2).2).2).2).1
theorem h608 : headC 136 71 1 true p608 PR608 1150 1034 0 U608 111 1136 136916 2119 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee55).2).2).2).2).2).2).2).2).2).2).2
theorem ee575 : and (gapC PR215 1066 1065 U215 518 18) (leftC 71 PR465 1150 1043 U465 1043 [] 2147483647) = true := by decide +kernel
theorem g215_518 : gapC PR215 1066 1065 U215 518 18 = true := (and_t.mp ee575).1
theorem l465_0 : leftC 71 PR465 1150 1043 U465 1043 [] 2147483647 = true := (and_t.mp ee575).2
theorem ee902 : and (gapC PR247 1150 1001 U247 384 456) (rightsC 71 360 PR452 1150 1149 U452 111 1707 174 [([], 4294967295)]) = true := by decide +kernel
theorem g247_384 : gapC PR247 1150 1001 U247 384 456 = true := (and_t.mp ee902).1
theorem r452_0 : rightsC 71 360 PR452 1150 1149 U452 111 1707 174 [([], 4294967295)] = true := (and_t.mp ee902).2
theorem g250_302 : gapC PR250 1150 1094 U250 302 478 = true := by decide +kernel
theorem g26_0 : gapC PR26 1150 1019 U26 0 840 = true := by decide +kernel
end N7

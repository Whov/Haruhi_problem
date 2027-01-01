import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee51 : and (gapC PR162 1150 1062 U162 0 700) (and (headC 136 71 1 true p482 PR482 1150 1029 0 U482 111 1110 136733 2297) (and (headC 136 71 1 true p484 PR484 1150 1011 0 U484 240 3678 132414 1998) (and (headC 136 71 1 true p485 PR485 1066 971 0 U485 98 1034 123337 1291) (and (headC 136 71 1 true p490 PR490 1150 995 0 U490 169 3974 132375 2021) (and (headC 136 71 1 true p491 PR491 1150 1001 0 U491 219 1806 131580 1672) (and (headC 136 71 1 true p494 PR494 1150 1075 0 U494 111 444 137251 1825) (and (headC 136 71 1 true p496 PR496 982 981 0 U496 169 1712 109858 5036) (and (headC 136 71 1 true p499 PR499 1150 1020 0 U499 182 4032 136494 2527) (and (headC 136 71 1 true p500 PR500 1150 1002 0 U500 140 1008 134574 2129) (and (headC 136 71 1 true p503 PR503 1150 1077 0 U503 182 4873 136420 2658) (headC 136 71 1 true p507 PR507 1150 1058 0 U507 232 1682 136147 1762))))))))))) = true := by decide +kernel
theorem g162_0 : gapC PR162 1150 1062 U162 0 700 = true := (and_t.mp ee51).1
theorem h482 : headC 136 71 1 true p482 PR482 1150 1029 0 U482 111 1110 136733 2297 = true := (and_t.mp (and_t.mp ee51).2).1
theorem h484 : headC 136 71 1 true p484 PR484 1150 1011 0 U484 240 3678 132414 1998 = true := (and_t.mp (and_t.mp (and_t.mp ee51).2).2).1
theorem h485 : headC 136 71 1 true p485 PR485 1066 971 0 U485 98 1034 123337 1291 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee51).2).2).2).1
theorem h490 : headC 136 71 1 true p490 PR490 1150 995 0 U490 169 3974 132375 2021 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee51).2).2).2).2).1
theorem h491 : headC 136 71 1 true p491 PR491 1150 1001 0 U491 219 1806 131580 1672 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee51).2).2).2).2).2).1
theorem h494 : headC 136 71 1 true p494 PR494 1150 1075 0 U494 111 444 137251 1825 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee51).2).2).2).2).2).2).1
theorem h496 : headC 136 71 1 true p496 PR496 982 981 0 U496 169 1712 109858 5036 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee51).2).2).2).2).2).2).2).1
theorem h499 : headC 136 71 1 true p499 PR499 1150 1020 0 U499 182 4032 136494 2527 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee51).2).2).2).2).2).2).2).2).1
theorem h500 : headC 136 71 1 true p500 PR500 1150 1002 0 U500 140 1008 134574 2129 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee51).2).2).2).2).2).2).2).2).2).1
theorem h503 : headC 136 71 1 true p503 PR503 1150 1077 0 U503 182 4873 136420 2658 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee51).2).2).2).2).2).2).2).2).2).2).1
theorem h507 : headC 136 71 1 true p507 PR507 1150 1058 0 U507 232 1682 136147 1762 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee51).2).2).2).2).2).2).2).2).2).2).2
theorem ee914 : and (gapC PR388 1150 1124 U388 482 358) (rightsC 71 360 PR399 1150 1148 U399 161 1727 326 [([], 4294967295)]) = true := by decide +kernel
theorem g388_482 : gapC PR388 1150 1124 U388 482 358 = true := (and_t.mp ee914).1
theorem r399_0 : rightsC 71 360 PR399 1150 1148 U399 161 1727 326 [([], 4294967295)] = true := (and_t.mp ee914).2
theorem ee619 : and (rightsC 71 360 PR610 1150 1149 U610 324 1383 1922 [([], 4160749567), ([27, 29], 3758096383)]) (gapC PR596 1150 1053 U596 752 88) = true := by decide +kernel
theorem r610_0 : rightsC 71 360 PR610 1150 1149 U610 324 1383 1922 [([], 4160749567), ([27, 29], 3758096383)] = true := (and_t.mp ee619).1
theorem g596_752 : gapC PR596 1150 1053 U596 752 88 = true := (and_t.mp ee619).2
theorem g156_0 : gapC PR156 1150 1005 U156 0 549 = true := by decide +kernel
theorem g610_252 : gapC PR610 1150 1149 U610 252 12 = true := by decide +kernel
end N7

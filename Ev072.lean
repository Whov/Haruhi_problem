import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1177 : and (deadC 71 360 p668 U668 11 2991) (and (deadC 71 360 p727 U727 35 4533) (and (deadC 71 360 p749 U749 48 1967) (and (deadC 71 360 p881 U881 1 3734) (and (deadC 71 360 p882 U882 1 3839) (and (deadC 71 360 p925 U925 1 3734) (and (deadC 71 360 p926 U926 1 3839) (and (deadC 71 360 p961 U961 1 3734) (and (deadC 71 360 p997 U997 1 3734) (and (deadC 71 360 p1033 U1033 43 4112) (and (deadC 71 360 p1036 U1036 54 2821) (deadC 71 360 p1038 U1038 33 2430))))))))))) = true := by decide +kernel
theorem s668 : deadC 71 360 p668 U668 11 2991 = true := (and_t.mp ee1177).1
theorem s727 : deadC 71 360 p727 U727 35 4533 = true := (and_t.mp (and_t.mp ee1177).2).1
theorem s749 : deadC 71 360 p749 U749 48 1967 = true := (and_t.mp (and_t.mp (and_t.mp ee1177).2).2).1
theorem s881 : deadC 71 360 p881 U881 1 3734 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1177).2).2).2).1
theorem s882 : deadC 71 360 p882 U882 1 3839 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1177).2).2).2).2).1
theorem s925 : deadC 71 360 p925 U925 1 3734 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1177).2).2).2).2).2).1
theorem s926 : deadC 71 360 p926 U926 1 3839 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1177).2).2).2).2).2).2).1
theorem s961 : deadC 71 360 p961 U961 1 3734 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1177).2).2).2).2).2).2).2).1
theorem s997 : deadC 71 360 p997 U997 1 3734 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1177).2).2).2).2).2).2).2).2).1
theorem s1033 : deadC 71 360 p1033 U1033 43 4112 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1177).2).2).2).2).2).2).2).2).2).1
theorem s1036 : deadC 71 360 p1036 U1036 54 2821 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1177).2).2).2).2).2).2).2).2).2).2).1
theorem s1038 : deadC 71 360 p1038 U1038 33 2430 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1177).2).2).2).2).2).2).2).2).2).2).2
theorem ee949 : and (rightsC 71 360 PR97 1150 1149 U97 182 2393 3050 [([], 4294967295)]) (gapC PR514 1150 1041 U514 563 277) = true := by decide +kernel
theorem r97_0 : rightsC 71 360 PR97 1150 1149 U97 182 2393 3050 [([], 4294967295)] = true := (and_t.mp ee949).1
theorem g514_563 : gapC PR514 1150 1041 U514 563 277 = true := (and_t.mp ee949).2
theorem ee596 : and (gapC PR15 1150 1034 U15 0 840) (smallC 136 71 360 1 true p333 [([], 4294967295)] PR333 1150 795 0 U333 378 4393 94350 746) = true := by decide +kernel
theorem g15_0 : gapC PR15 1150 1034 U15 0 840 = true := (and_t.mp ee596).1
theorem s333 : smallC 136 71 360 1 true p333 [([], 4294967295)] PR333 1150 795 0 U333 378 4393 94350 746 = true := (and_t.mp ee596).2
theorem g209_432 : gapC PR209 1150 1106 U209 432 222 = true := by decide +kernel
theorem g352_294 : gapC PR352 1150 1149 U352 294 140 = true := by decide +kernel
end N7

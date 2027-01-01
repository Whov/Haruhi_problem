import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1179 : and (deadC 71 360 p787 U787 72 1281) (and (deadC 71 360 p810 U810 72 1281) (and (deadC 71 360 p821 U821 3 5018) (and (deadC 71 360 p675 U675 35 3606) (and (deadC 71 360 p680 U680 48 254) (and (deadC 71 360 p681 U681 48 254) (and (deadC 71 360 p686 U686 48 254) (and (deadC 71 360 p687 U687 48 254) (and (deadC 71 360 p706 U706 48 254) (and (deadC 71 360 p766 U766 11 2989) (and (deadC 71 360 p880 U880 1 4223) (deadC 71 360 p924 U924 1 4223))))))))))) = true := by decide +kernel
theorem s787 : deadC 71 360 p787 U787 72 1281 = true := (and_t.mp ee1179).1
theorem s810 : deadC 71 360 p810 U810 72 1281 = true := (and_t.mp (and_t.mp ee1179).2).1
theorem s821 : deadC 71 360 p821 U821 3 5018 = true := (and_t.mp (and_t.mp (and_t.mp ee1179).2).2).1
theorem s675 : deadC 71 360 p675 U675 35 3606 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1179).2).2).2).1
theorem s680 : deadC 71 360 p680 U680 48 254 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1179).2).2).2).2).1
theorem s681 : deadC 71 360 p681 U681 48 254 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1179).2).2).2).2).2).1
theorem s686 : deadC 71 360 p686 U686 48 254 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1179).2).2).2).2).2).2).1
theorem s687 : deadC 71 360 p687 U687 48 254 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1179).2).2).2).2).2).2).2).1
theorem s706 : deadC 71 360 p706 U706 48 254 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1179).2).2).2).2).2).2).2).2).1
theorem s766 : deadC 71 360 p766 U766 11 2989 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1179).2).2).2).2).2).2).2).2).2).1
theorem s880 : deadC 71 360 p880 U880 1 4223 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1179).2).2).2).2).2).2).2).2).2).2).1
theorem s924 : deadC 71 360 p924 U924 1 4223 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1179).2).2).2).2).2).2).2).2).2).2).2
theorem ee871 : and (gapC PR215 1066 1065 U215 50 6) (gapC PR278 1150 1116 U278 564 276) = true := by decide +kernel
theorem g215_50 : gapC PR215 1066 1065 U215 50 6 = true := (and_t.mp ee871).1
theorem g278_564 : gapC PR278 1150 1116 U278 564 276 = true := (and_t.mp ee871).2
theorem ee873 : and (gapC PR612 1150 1224 U612 30 2) (rightsC 71 360 PR503 1150 1077 U503 182 2658 4873 [([], 4294967295)]) = true := by decide +kernel
theorem g612_30 : gapC PR612 1150 1224 U612 30 2 = true := (and_t.mp ee873).1
theorem r503_0 : rightsC 71 360 PR503 1150 1077 U503 182 2658 4873 [([], 4294967295)] = true := (and_t.mp ee873).2
theorem g583_0 : gapC PR583 1150 1007 U583 0 715 = true := by decide +kernel
theorem s326 : smallC 136 71 360 1 true p326 [([], 4294967295)] PR326 1150 978 0 U326 119 2366 132797 2732 = true := by decide +kernel
end N7

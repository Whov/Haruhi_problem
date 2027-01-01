import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1141 : and (gapC PR205 1150 1147 U205 770 70) (and (smallC 136 71 360 1 true p89 [([], 4294967295)] PR89 1150 853 0 U89 148 963 127226 5878) (and (gapC PR21 1150 1068 U21 566 274) (and (leftC 71 PR543 1150 1058 U543 1058 [] 2147483647) (rightsC 71 360 PR244 1150 1111 U244 98 2210 986 [([], 4294967295)])))) = true := by decide +kernel
theorem g205_770 : gapC PR205 1150 1147 U205 770 70 = true := (and_t.mp ee1141).1
theorem s89 : smallC 136 71 360 1 true p89 [([], 4294967295)] PR89 1150 853 0 U89 148 963 127226 5878 = true := (and_t.mp (and_t.mp ee1141).2).1
theorem g21_566 : gapC PR21 1150 1068 U21 566 274 = true := (and_t.mp (and_t.mp (and_t.mp ee1141).2).2).1
theorem l543_0 : leftC 71 PR543 1150 1058 U543 1058 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1141).2).2).2).1
theorem r244_0 : rightsC 71 360 PR244 1150 1111 U244 98 2210 986 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1141).2).2).2).2
theorem ee637 : and (smallC 136 71 360 1 true p592 [([], 4294967295)] PR592 1150 1000 0 U592 161 421 135151 2700) (leftC 71 PR494 1150 1075 U494 1075 [] 2147483647) = true := by decide +kernel
theorem s592 : smallC 136 71 360 1 true p592 [([], 4294967295)] PR592 1150 1000 0 U592 161 421 135151 2700 = true := (and_t.mp ee637).1
theorem l494_0 : leftC 71 PR494 1150 1075 U494 1075 [] 2147483647 = true := (and_t.mp ee637).2
theorem ee844 : and (gapC PR220 1150 1126 U220 410 430) (rightsC 71 360 PR15 1150 1034 U15 161 2442 420 [([], 4294967295)]) = true := by decide +kernel
theorem g220_410 : gapC PR220 1150 1126 U220 410 430 = true := (and_t.mp ee844).1
theorem r15_0 : rightsC 71 360 PR15 1150 1034 U15 161 2442 420 [([], 4294967295)] = true := (and_t.mp ee844).2
theorem g519_0 : gapC PR519 1150 1075 U519 0 681 = true := by decide +kernel
theorem g610_326 : gapC PR610 1150 1149 U610 326 22 = true := by decide +kernel
end N7

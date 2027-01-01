import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1103 : and (gapC PR436 1150 1149 U436 614 226) (smallC 136 71 360 1 true p587 [([], 4294967295)] PR587 1150 975 0 U587 140 420 131494 5182) = true := by decide +kernel
theorem g436_614 : gapC PR436 1150 1149 U436 614 226 = true := (and_t.mp ee1103).1
theorem s587 : smallC 136 71 360 1 true p587 [([], 4294967295)] PR587 1150 975 0 U587 140 420 131494 5182 = true := (and_t.mp ee1103).2
theorem ee915 : and (gapC PR513 1150 1078 U513 410 430) (gapC PR231 1150 1148 U231 675 165) = true := by decide +kernel
theorem g513_410 : gapC PR513 1150 1078 U513 410 430 = true := (and_t.mp ee915).1
theorem g231_675 : gapC PR231 1150 1148 U231 675 165 = true := (and_t.mp ee915).2
theorem ee846 : and (gapC PR328 1150 1103 U328 512 328) (gapC PR197 1150 1086 U197 624 216) = true := by decide +kernel
theorem g328_512 : gapC PR328 1150 1103 U328 512 328 = true := (and_t.mp ee846).1
theorem g197_624 : gapC PR197 1150 1086 U197 624 216 = true := (and_t.mp ee846).2
theorem ee1007 : and (gapC PR305 1150 1129 U305 552 288) (gapC PR549 1150 1037 U549 488 352) = true := by decide +kernel
theorem g305_552 : gapC PR305 1150 1129 U305 552 288 = true := (and_t.mp ee1007).1
theorem g549_488 : gapC PR549 1150 1037 U549 488 352 = true := (and_t.mp ee1007).2
theorem g39_0 : gapC PR39 1150 1058 U39 0 396 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee16 : and (gapC PR34 1150 1147 U34 362 442) (leftC 71 PR118 1150 1106 U118 1106 [] 2147483647) = true := by decide +kernel
theorem g34_362 : gapC PR34 1150 1147 U34 362 442 = true := (and_t.mp ee16).1
theorem l118_0 : leftC 71 PR118 1150 1106 U118 1106 [] 2147483647 = true := (and_t.mp ee16).2
theorem ee450 : and (gapC PR45 1150 1028 U45 0 486) (leftC 71 PR456 1150 1043 U456 1043 [] 2147483647) = true := by decide +kernel
theorem g45_0 : gapC PR45 1150 1028 U45 0 486 = true := (and_t.mp ee450).1
theorem l456_0 : leftC 71 PR456 1150 1043 U456 1043 [] 2147483647 = true := (and_t.mp ee450).2
theorem ee1101 : and (gapC PR252 1150 1091 U252 536 304) (gapC PR148 1150 1068 U148 486 354) = true := by decide +kernel
theorem g252_536 : gapC PR252 1150 1091 U252 536 304 = true := (and_t.mp ee1101).1
theorem g148_486 : gapC PR148 1150 1068 U148 486 354 = true := (and_t.mp ee1101).2
theorem ee1020 : and (gapC PR330 1150 1123 U330 440 400) (smallC 136 71 360 1 true p550 [([], 4294967295)] PR550 1150 916 0 U550 177 4164 128636 2231) = true := by decide +kernel
theorem g330_440 : gapC PR330 1150 1123 U330 440 400 = true := (and_t.mp ee1020).1
theorem s550 : smallC 136 71 360 1 true p550 [([], 4294967295)] PR550 1150 916 0 U550 177 4164 128636 2231 = true := (and_t.mp ee1020).2
theorem g204_0 : gapC PR204 1150 983 U204 0 459 = true := by decide +kernel
end N7

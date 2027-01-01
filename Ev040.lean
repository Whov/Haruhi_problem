import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1139 : and (rightsC 71 360 PR258 1150 1139 U258 140 1805 1970 [([], 4294967295)]) (and (gapC PR503 1150 1077 U503 564 276) (and (smallC 136 71 360 1 true p113 [([], 4294967295)] PR113 1150 865 0 U113 148 963 128200 4916) (and (smallC 136 71 360 1 true p40 [([], 4294967295)] PR40 1150 877 0 U40 164 3174 123894 2334) (rightsC 71 360 PR168 1150 1007 U168 169 1899 390 [([], 4294967295)])))) = true := by decide +kernel
theorem r258_0 : rightsC 71 360 PR258 1150 1139 U258 140 1805 1970 [([], 4294967295)] = true := (and_t.mp ee1139).1
theorem g503_564 : gapC PR503 1150 1077 U503 564 276 = true := (and_t.mp (and_t.mp ee1139).2).1
theorem s113 : smallC 136 71 360 1 true p113 [([], 4294967295)] PR113 1150 865 0 U113 148 963 128200 4916 = true := (and_t.mp (and_t.mp (and_t.mp ee1139).2).2).1
theorem s40 : smallC 136 71 360 1 true p40 [([], 4294967295)] PR40 1150 877 0 U40 164 3174 123894 2334 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1139).2).2).2).1
theorem r168_0 : rightsC 71 360 PR168 1150 1007 U168 169 1899 390 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1139).2).2).2).2
theorem ee608 : and (gapC PR38 1150 1112 U38 0 170) (leftC 71 PR438 1090 993 U438 993 [] 2147483647) = true := by decide +kernel
theorem g38_0 : gapC PR38 1150 1112 U38 0 170 = true := (and_t.mp ee608).1
theorem l438_0 : leftC 71 PR438 1090 993 U438 993 [] 2147483647 = true := (and_t.mp ee608).2
theorem ee814 : and (leftC 71 PR135 1150 1149 U135 1149 [] 2147483647) (leftC 71 PR217 1150 1149 U217 1149 [] 2147483647) = true := by decide +kernel
theorem l135_0 : leftC 71 PR135 1150 1149 U135 1149 [] 2147483647 = true := (and_t.mp ee814).1
theorem l217_0 : leftC 71 PR217 1150 1149 U217 1149 [] 2147483647 = true := (and_t.mp ee814).2
theorem g259_0 : gapC PR259 1150 1047 U259 0 398 = true := by decide +kernel
theorem g393_0 : gapC PR393 1150 1090 U393 0 194 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee342 : and (gapC PR245 1150 1139 U245 0 366) (rightsC 71 360 PR529 1150 1095 U529 169 2127 2263 [([], 4294967295)]) = true := by decide +kernel
theorem g245_0 : gapC PR245 1150 1139 U245 0 366 = true := (and_t.mp ee342).1
theorem r529_0 : rightsC 71 360 PR529 1150 1095 U529 169 2127 2263 [([], 4294967295)] = true := (and_t.mp ee342).2
theorem ee651 : and (rightsC 71 360 PR231 1150 1148 U231 140 2072 1470 [([], 4160749567)]) (leftC 71 PR539 1150 1052 U539 1052 [] 2147483647) = true := by decide +kernel
theorem r231_1 : rightsC 71 360 PR231 1150 1148 U231 140 2072 1470 [([], 4160749567)] = true := (and_t.mp ee651).1
theorem l539_0 : leftC 71 PR539 1150 1052 U539 1052 [] 2147483647 = true := (and_t.mp ee651).2
theorem ee928 : and (smallC 136 71 360 1 true p532 [([], 4294967295)] PR532 1090 880 0 U532 169 1742 124507 2814) (smallC 136 71 360 1 true p91 [([], 4294967295)] PR91 1150 874 0 U91 219 1469 129778 3347) = true := by decide +kernel
theorem s532 : smallC 136 71 360 1 true p532 [([], 4294967295)] PR532 1090 880 0 U532 169 1742 124507 2814 = true := (and_t.mp ee928).1
theorem s91 : smallC 136 71 360 1 true p91 [([], 4294967295)] PR91 1150 874 0 U91 219 1469 129778 3347 = true := (and_t.mp ee928).2
theorem ee1051 : and (gapC PR403 1150 1026 U403 428 412) (rightsC 71 360 PR305 1150 1129 U305 140 1901 750 [([], 4294967295)]) = true := by decide +kernel
theorem g403_428 : gapC PR403 1150 1026 U403 428 412 = true := (and_t.mp ee1051).1
theorem r305_0 : rightsC 71 360 PR305 1150 1129 U305 140 1901 750 [([], 4294967295)] = true := (and_t.mp ee1051).2
theorem g97_326 : gapC PR97 1150 1149 U97 326 349 = true := by decide +kernel
end N7

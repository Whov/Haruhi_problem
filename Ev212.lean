import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1090 : and (gapC PR215 1066 1065 U215 426 8) (gapC PR490 1150 995 U490 479 361) = true := by decide +kernel
theorem g215_426 : gapC PR215 1066 1065 U215 426 8 = true := (and_t.mp ee1090).1
theorem g490_479 : gapC PR490 1150 995 U490 479 361 = true := (and_t.mp ee1090).2
theorem ee746 : and (smallC 136 71 360 1 true p7 [([], 4294967295)] PR7 1150 961 0 U7 140 667 134124 2538) (leftC 71 PR460 1066 1026 U460 1026 [] 2147483647) = true := by decide +kernel
theorem s7 : smallC 136 71 360 1 true p7 [([], 4294967295)] PR7 1150 961 0 U7 140 667 134124 2538 = true := (and_t.mp ee746).1
theorem l460_0 : leftC 71 PR460 1066 1026 U460 1026 [] 2147483647 = true := (and_t.mp ee746).2
theorem ee755 : and (rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([26, 5], 4294967295), ([25, 29, 29, 29], 4160749567)]) (rightsC 71 360 PR313 1150 1149 U313 182 2261 924 [([], 4294967295)]) = true := by decide +kernel
theorem r135_5 : rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([26, 5], 4294967295), ([25, 29, 29, 29], 4160749567)] = true := (and_t.mp ee755).1
theorem r313_0 : rightsC 71 360 PR313 1150 1149 U313 182 2261 924 [([], 4294967295)] = true := (and_t.mp ee755).2
theorem ee647 : and (gapC PR364 1150 1147 U364 0 78) (smallC 136 71 360 1 true p344 [([], 4294967295)] PR344 1150 1042 0 U344 399 3152 95451 1042) = true := by decide +kernel
theorem g364_0 : gapC PR364 1150 1147 U364 0 78 = true := (and_t.mp ee647).1
theorem s344 : smallC 136 71 360 1 true p344 [([], 4294967295)] PR344 1150 1042 0 U344 399 3152 95451 1042 = true := (and_t.mp ee647).2
theorem g57_360 : gapC PR57 1150 1106 U57 360 301 = true := by decide +kernel
end N7

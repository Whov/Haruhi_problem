import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee9 : and (gapC PR213 1150 1084 U213 360 365) (and (leftC 71 PR562 1150 1069 U562 1069 [] 2147483647) (leftC 71 PR397 1150 955 U397 955 [] 2147483647)) = true := by decide +kernel
theorem g213_360 : gapC PR213 1150 1084 U213 360 365 = true := (and_t.mp ee9).1
theorem l562_0 : leftC 71 PR562 1150 1069 U562 1069 [] 2147483647 = true := (and_t.mp (and_t.mp ee9).2).1
theorem l397_0 : leftC 71 PR397 1150 955 U397 955 [] 2147483647 = true := (and_t.mp (and_t.mp ee9).2).2
theorem ee306 : and (gapC PR44 1150 1095 U44 0 302) (leftC 71 PR308 1150 1004 U308 1004 [] 2147483647) = true := by decide +kernel
theorem g44_0 : gapC PR44 1150 1095 U44 0 302 = true := (and_t.mp ee306).1
theorem l308_0 : leftC 71 PR308 1150 1004 U308 1004 [] 2147483647 = true := (and_t.mp ee306).2
theorem ee1010 : and (gapC PR149 1150 1148 U149 533 307) (smallC 136 71 360 1 true p181 [([], 4294967295)] PR181 1150 1034 0 U181 140 3434 131468 5267) = true := by decide +kernel
theorem g149_533 : gapC PR149 1150 1148 U149 533 307 = true := (and_t.mp ee1010).1
theorem s181 : smallC 136 71 360 1 true p181 [([], 4294967295)] PR181 1150 1034 0 U181 140 3434 131468 5267 = true := (and_t.mp ee1010).2
theorem g364_482 : gapC PR364 1150 1147 U364 482 48 = true := by decide +kernel
theorem g609_302 : gapC PR609 1150 1018 U609 302 268 = true := by decide +kernel
theorem r293_0 : rightsC 71 360 PR293 1090 1085 U293 182 1823 3318 [([29, 27], 4294967295), ([], 3758096383)] = true := by decide +kernel
end N7

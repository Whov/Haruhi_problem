import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1127 : and (smallC 136 71 360 1 true p382 [([], 4294967295)] PR382 1150 763 0 U382 48 4787 130754 4560) (and (rightsC 71 360 PR466 1150 1020 U466 169 1916 3974 [([], 4294967295)]) (smallC 136 71 360 1 true p6 [([], 4294967295)] PR6 1150 957 0 U6 206 24 125976 2632)) = true := by decide +kernel
theorem s382 : smallC 136 71 360 1 true p382 [([], 4294967295)] PR382 1150 763 0 U382 48 4787 130754 4560 = true := (and_t.mp ee1127).1
theorem r466_0 : rightsC 71 360 PR466 1150 1020 U466 169 1916 3974 [([], 4294967295)] = true := (and_t.mp (and_t.mp ee1127).2).1
theorem s6 : smallC 136 71 360 1 true p6 [([], 4294967295)] PR6 1150 957 0 U6 206 24 125976 2632 = true := (and_t.mp (and_t.mp ee1127).2).2
theorem ee625 : and (gapC PR52 1150 1149 U52 206 190) (leftC 71 PR450 1150 1123 U450 1123 [] 2147483647) = true := by decide +kernel
theorem g52_206 : gapC PR52 1150 1149 U52 206 190 = true := (and_t.mp ee625).1
theorem l450_0 : leftC 71 PR450 1150 1123 U450 1123 [] 2147483647 = true := (and_t.mp ee625).2
theorem ee781 : and (smallC 136 71 360 1 true p17 [([], 4294967295)] PR17 1150 1059 0 U17 119 1008 132468 3142) (gapC PR485 1066 971 U485 757 83) = true := by decide +kernel
theorem s17 : smallC 136 71 360 1 true p17 [([], 4294967295)] PR17 1150 1059 0 U17 119 1008 132468 3142 = true := (and_t.mp ee781).1
theorem g485_757 : gapC PR485 1066 971 U485 757 83 = true := (and_t.mp ee781).2
theorem g325_270 : gapC PR325 1150 1096 U325 270 181 = true := by decide +kernel
theorem g329_0 : gapC PR329 1150 1058 U329 0 727 = true := by decide +kernel
theorem g610_25 : gapC PR610 1150 1149 U610 25 37 = true := by decide +kernel
end N7

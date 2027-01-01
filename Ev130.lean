import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee374 : and (gapC PR170 1150 1147 U170 0 394) (leftC 71 PR138 1150 986 U138 986 [] 2147483647) = true := by decide +kernel
theorem g170_0 : gapC PR170 1150 1147 U170 0 394 = true := (and_t.mp ee374).1
theorem l138_0 : leftC 71 PR138 1150 986 U138 986 [] 2147483647 = true := (and_t.mp ee374).2
theorem ee800 : and (gapC PR416 1150 1149 U416 494 58) (gapC PR282 1150 1115 U282 642 198) = true := by decide +kernel
theorem g416_494 : gapC PR416 1150 1149 U416 494 58 = true := (and_t.mp ee800).1
theorem g282_642 : gapC PR282 1150 1115 U282 642 198 = true := (and_t.mp ee800).2
theorem ee884 : and (smallC 136 71 360 1 true p405 [([], 4294967295)] PR405 1150 942 0 U405 227 1742 128028 1715) (rightsC 71 360 PR431 1150 1070 U431 211 1874 2664 [([], 4294967295)]) = true := by decide +kernel
theorem s405 : smallC 136 71 360 1 true p405 [([], 4294967295)] PR405 1150 942 0 U405 227 1742 128028 1715 = true := (and_t.mp ee884).1
theorem r431_0 : rightsC 71 360 PR431 1150 1070 U431 211 1874 2664 [([], 4294967295)] = true := (and_t.mp ee884).2
theorem ee975 : and (rightsC 71 360 PR610 1150 1149 U610 324 1383 1922 [([27], 3758096383)]) (gapC PR610 1150 1149 U610 0 24) = true := by decide +kernel
theorem r610_2 : rightsC 71 360 PR610 1150 1149 U610 324 1383 1922 [([27], 3758096383)] = true := (and_t.mp ee975).1
theorem g610_0 : gapC PR610 1150 1149 U610 0 24 = true := (and_t.mp ee975).2
theorem g612_180 : gapC PR612 1150 1224 U612 180 12 = true := by decide +kernel
end N7

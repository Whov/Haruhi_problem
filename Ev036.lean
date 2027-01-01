import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1142 : and (rightsC 71 360 PR594 1150 1042 U594 161 2624 420 [([], 4294967295)]) (and (leftC 71 PR370 1150 1127 U370 1127 [] 2147483647) (and (gapC PR213 1150 1084 U213 725 115) (and (rightsC 71 360 PR582 1150 1053 U582 119 2027 1500 [([], 4294967295)]) (and (gapC PR53 1150 1143 U53 769 71) (smallC 136 71 360 1 true p121 [([], 4294967295)] PR121 1150 869 0 U121 180 896 117042 2278))))) = true := by decide +kernel
theorem r594_0 : rightsC 71 360 PR594 1150 1042 U594 161 2624 420 [([], 4294967295)] = true := (and_t.mp ee1142).1
theorem l370_0 : leftC 71 PR370 1150 1127 U370 1127 [] 2147483647 = true := (and_t.mp (and_t.mp ee1142).2).1
theorem g213_725 : gapC PR213 1150 1084 U213 725 115 = true := (and_t.mp (and_t.mp (and_t.mp ee1142).2).2).1
theorem r582_0 : rightsC 71 360 PR582 1150 1053 U582 119 2027 1500 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1142).2).2).2).1
theorem g53_769 : gapC PR53 1150 1143 U53 769 71 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1142).2).2).2).2).1
theorem s121 : smallC 136 71 360 1 true p121 [([], 4294967295)] PR121 1150 869 0 U121 180 896 117042 2278 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1142).2).2).2).2).2
theorem ee639 : and (gapC PR610 1150 1149 U610 301 17) (leftC 71 PR507 1150 1058 U507 1058 [] 2147483647) = true := by decide +kernel
theorem g610_301 : gapC PR610 1150 1149 U610 301 17 = true := (and_t.mp ee639).1
theorem l507_0 : leftC 71 PR507 1150 1058 U507 1058 [] 2147483647 = true := (and_t.mp ee639).2
theorem ee792 : and (smallC 136 71 360 1 true p29 [([], 4294967295)] PR29 1150 959 0 U29 161 1863 134136 3674) (rightsC 71 360 PR376 1150 987 U376 211 1988 1278 [([], 4294967295)]) = true := by decide +kernel
theorem s29 : smallC 136 71 360 1 true p29 [([], 4294967295)] PR29 1150 959 0 U29 161 1863 134136 3674 = true := (and_t.mp ee792).1
theorem r376_0 : rightsC 71 360 PR376 1150 987 U376 211 1988 1278 [([], 4294967295)] = true := (and_t.mp ee792).2
theorem g11_204 : gapC PR11 1150 1111 U11 204 209 = true := by decide +kernel
theorem g352_0 : gapC PR352 1150 1149 U352 0 170 = true := by decide +kernel
end N7

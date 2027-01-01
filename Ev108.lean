import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee3 : and (gapC PR581 1150 1102 U581 432 136) (leftC 71 PR393 1150 1090 U393 1090 [] 2147483647) = true := by decide +kernel
theorem g581_432 : gapC PR581 1150 1102 U581 432 136 = true := (and_t.mp ee3).1
theorem l393_0 : leftC 71 PR393 1150 1090 U393 1090 [] 2147483647 = true := (and_t.mp ee3).2
theorem ee348 : and (gapC PR290 1150 1138 U290 0 132) (leftC 71 PR18 1150 989 U18 989 [] 2147483647) = true := by decide +kernel
theorem g290_0 : gapC PR290 1150 1138 U290 0 132 = true := (and_t.mp ee348).1
theorem l18_0 : leftC 71 PR18 1150 989 U18 989 [] 2147483647 = true := (and_t.mp ee348).2
theorem ee523 : and (gapC PR239 1150 1123 U239 195 167) (leftC 71 PR248 1150 1074 U248 1074 [] 2147483647) = true := by decide +kernel
theorem g239_195 : gapC PR239 1150 1123 U239 195 167 = true := (and_t.mp ee523).1
theorem l248_0 : leftC 71 PR248 1150 1074 U248 1074 [] 2147483647 = true := (and_t.mp ee523).2
theorem ee1057 : and (rightsC 71 360 PR164 1150 1097 U164 182 2489 3074 [([], 4294967295)]) (rightsC 71 360 PR163 1150 1057 U163 111 2563 3276 [([], 4294967295)]) = true := by decide +kernel
theorem r164_0 : rightsC 71 360 PR164 1150 1097 U164 182 2489 3074 [([], 4294967295)] = true := (and_t.mp ee1057).1
theorem r163_0 : rightsC 71 360 PR163 1150 1057 U163 111 2563 3276 [([], 4294967295)] = true := (and_t.mp ee1057).2
theorem g8_0 : gapC PR8 1066 990 U8 0 396 = true := by decide +kernel
end N7

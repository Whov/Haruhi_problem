import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee272 : and (gapC PR548 1150 1080 U548 0 272) (leftC 71 PR24 1150 1042 U24 1042 [] 2147483647) = true := by decide +kernel
theorem g548_0 : gapC PR548 1150 1080 U548 0 272 = true := (and_t.mp ee272).1
theorem l24_0 : leftC 71 PR24 1150 1042 U24 1042 [] 2147483647 = true := (and_t.mp ee272).2
theorem ee875 : and (leftC 71 PR215 1066 1065 U215 1065 [] 2147483647) (rightsC 71 360 PR384 1150 1087 U384 161 2048 326 [([], 4294967295)]) = true := by decide +kernel
theorem l215_0 : leftC 71 PR215 1066 1065 U215 1065 [] 2147483647 = true := (and_t.mp ee875).1
theorem r384_0 : rightsC 71 360 PR384 1150 1087 U384 161 2048 326 [([], 4294967295)] = true := (and_t.mp ee875).2
theorem ee1099 : and (smallC 136 71 360 1 true p83 [([], 4294967295)] PR83 1150 958 0 U83 148 2263 131145 2064) (gapC PR612 1150 1224 U612 198 6) = true := by decide +kernel
theorem s83 : smallC 136 71 360 1 true p83 [([], 4294967295)] PR83 1150 958 0 U83 148 2263 131145 2064 = true := (and_t.mp ee1099).1
theorem g612_198 : gapC PR612 1150 1224 U612 198 6 = true := (and_t.mp ee1099).2
theorem ee597 : and (rightsC 71 360 PR11 1150 1111 U11 182 1746 420 [([], 4294967295)]) (leftC 71 PR514 1150 1041 U514 1041 [] 2147483647) = true := by decide +kernel
theorem r11_0 : rightsC 71 360 PR11 1150 1111 U11 182 1746 420 [([], 4294967295)] = true := (and_t.mp ee597).1
theorem l514_0 : leftC 71 PR514 1150 1041 U514 1041 [] 2147483647 = true := (and_t.mp ee597).2
theorem g225_0 : gapC PR225 1150 1142 U225 0 140 = true := by decide +kernel
end N7

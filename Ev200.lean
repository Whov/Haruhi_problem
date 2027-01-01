import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1108 : and (gapC PR44 1150 1095 U44 534 306) (leftC 71 PR124 1150 1146 U124 1146 [] 2147483647) = true := by decide +kernel
theorem g44_534 : gapC PR44 1150 1095 U44 534 306 = true := (and_t.mp ee1108).1
theorem l124_0 : leftC 71 PR124 1150 1146 U124 1146 [] 2147483647 = true := (and_t.mp ee1108).2
theorem ee939 : and (rightsC 71 360 PR477 1150 1067 U477 232 1729 3984 [([], 4294967295)]) (rightsC 71 360 PR259 1150 1047 U259 190 1818 390 [([], 4294967295)]) = true := by decide +kernel
theorem r477_0 : rightsC 71 360 PR477 1150 1067 U477 232 1729 3984 [([], 4294967295)] = true := (and_t.mp ee939).1
theorem r259_0 : rightsC 71 360 PR259 1150 1047 U259 190 1818 390 [([], 4294967295)] = true := (and_t.mp ee939).2
theorem ee880 : and (gapC PR612 1150 1224 U612 255 11) (smallC 136 71 360 1 true p188 [([], 4294967295)] PR188 832 616 0 U188 135 2052 89970 2999) = true := by decide +kernel
theorem g612_255 : gapC PR612 1150 1224 U612 255 11 = true := (and_t.mp ee880).1
theorem s188 : smallC 136 71 360 1 true p188 [([], 4294967295)] PR188 832 616 0 U188 135 2052 89970 2999 = true := (and_t.mp ee880).2
theorem ee648 : and (gapC PR303 1150 1149 U303 468 50) (leftC 71 PR225 1150 1142 U225 1142 [] 2147483647) = true := by decide +kernel
theorem g303_468 : gapC PR303 1150 1149 U303 468 50 = true := (and_t.mp ee648).1
theorem l225_0 : leftC 71 PR225 1150 1142 U225 1142 [] 2147483647 = true := (and_t.mp ee648).2
theorem g384_0 : gapC PR384 1150 1087 U384 0 488 = true := by decide +kernel
end N7

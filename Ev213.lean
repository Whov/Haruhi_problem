import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee211 : and (gapC PR102 1150 1149 U102 299 251) (leftC 71 PR335 1150 1085 U335 1085 [] 2147483647) = true := by decide +kernel
theorem g102_299 : gapC PR102 1150 1149 U102 299 251 = true := (and_t.mp ee211).1
theorem l335_0 : leftC 71 PR335 1150 1085 U335 1085 [] 2147483647 = true := (and_t.mp ee211).2
theorem ee756 : and (gapC PR612 1150 1224 U612 223 19) (smallC 136 71 360 1 true p487 [([], 4294967295)] PR487 1150 813 0 U487 193 26 121638 2226) = true := by decide +kernel
theorem g612_223 : gapC PR612 1150 1224 U612 223 19 = true := (and_t.mp ee756).1
theorem s487 : smallC 136 71 360 1 true p487 [([], 4294967295)] PR487 1150 813 0 U487 193 26 121638 2226 = true := (and_t.mp ee756).2
theorem ee807 : and (gapC PR612 1150 1224 U612 510 6) (smallC 136 71 360 1 true p142 [([], 4294967295)] PR142 1066 777 0 U142 164 3686 113946 3026) = true := by decide +kernel
theorem g612_510 : gapC PR612 1150 1224 U612 510 6 = true := (and_t.mp ee807).1
theorem s142 : smallC 136 71 360 1 true p142 [([], 4294967295)] PR142 1066 777 0 U142 164 3686 113946 3026 = true := (and_t.mp ee807).2
theorem ee505 : and (smallC 136 71 360 1 true p537 [([], 4294967295)] PR537 1150 1090 0 U537 169 3920 132356 2135) (leftC 71 PR224 1150 1117 U224 1117 [] 2147483647) = true := by decide +kernel
theorem s537 : smallC 136 71 360 1 true p537 [([], 4294967295)] PR537 1150 1090 0 U537 169 3920 132356 2135 = true := (and_t.mp ee505).1
theorem l224_0 : leftC 71 PR224 1150 1117 U224 1117 [] 2147483647 = true := (and_t.mp ee505).2
theorem g364_530 : gapC PR364 1150 1147 U364 530 236 = true := by decide +kernel
end N7

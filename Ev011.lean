import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee35 : and (gapC PR248 1150 1074 U248 0 286) (and (headC 136 71 1 true p240 PR240 1150 1056 0 U240 119 414 133516 2091) (and (headC 136 71 1 true p241 PR241 970 950 0 U241 140 534 113684 1727) (and (headC 136 71 1 true p242 PR242 1150 1134 0 U242 111 3150 136752 2383) (and (headC 136 71 1 true p243 PR243 1150 1053 0 U243 182 3048 136481 2573) (and (headC 136 71 1 true p244 PR244 1150 1111 0 U244 98 986 132302 2210) (and (headC 136 71 1 true p245 PR245 1150 1139 0 U245 111 3084 137427 1713) (and (headC 136 71 1 true p246 PR246 982 981 17 U246 169 3972 111002 3909) (and (headC 136 71 1 true p247 PR247 1150 1001 0 U247 111 3806 135699 3303) (and (headC 136 71 1 true p248 PR248 1150 1074 0 U248 211 4008 134713 2062) (and (headC 136 71 1 true p249 PR249 1150 1001 0 U249 190 276 133185 2367) (headC 136 71 1 true p250 PR250 1150 1094 0 U250 111 1950 136083 3012))))))))))) = true := by decide +kernel
theorem g248_0 : gapC PR248 1150 1074 U248 0 286 = true := (and_t.mp ee35).1
theorem h240 : headC 136 71 1 true p240 PR240 1150 1056 0 U240 119 414 133516 2091 = true := (and_t.mp (and_t.mp ee35).2).1
theorem h241 : headC 136 71 1 true p241 PR241 970 950 0 U241 140 534 113684 1727 = true := (and_t.mp (and_t.mp (and_t.mp ee35).2).2).1
theorem h242 : headC 136 71 1 true p242 PR242 1150 1134 0 U242 111 3150 136752 2383 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee35).2).2).2).1
theorem h243 : headC 136 71 1 true p243 PR243 1150 1053 0 U243 182 3048 136481 2573 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee35).2).2).2).2).1
theorem h244 : headC 136 71 1 true p244 PR244 1150 1111 0 U244 98 986 132302 2210 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee35).2).2).2).2).2).1
theorem h245 : headC 136 71 1 true p245 PR245 1150 1139 0 U245 111 3084 137427 1713 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee35).2).2).2).2).2).2).1
theorem h246 : headC 136 71 1 true p246 PR246 982 981 17 U246 169 3972 111002 3909 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee35).2).2).2).2).2).2).2).1
theorem h247 : headC 136 71 1 true p247 PR247 1150 1001 0 U247 111 3806 135699 3303 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee35).2).2).2).2).2).2).2).2).1
theorem h248 : headC 136 71 1 true p248 PR248 1150 1074 0 U248 211 4008 134713 2062 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee35).2).2).2).2).2).2).2).2).2).1
theorem h249 : headC 136 71 1 true p249 PR249 1150 1001 0 U249 190 276 133185 2367 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee35).2).2).2).2).2).2).2).2).2).2).1
theorem h250 : headC 136 71 1 true p250 PR250 1150 1094 0 U250 111 1950 136083 3012 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee35).2).2).2).2).2).2).2).2).2).2).2
theorem ee793 : and (gapC PR103 1150 968 U103 0 840) (gapC PR146 1150 1064 U146 631 209) = true := by decide +kernel
theorem g103_0 : gapC PR103 1150 968 U103 0 840 = true := (and_t.mp ee793).1
theorem g146_631 : gapC PR146 1150 1064 U146 631 209 = true := (and_t.mp ee793).2
theorem ee889 : and (gapC PR610 1150 1149 U610 554 6) (rightsC 71 360 PR240 1150 1056 U240 119 2091 414 [([], 4294967295)]) = true := by decide +kernel
theorem g610_554 : gapC PR610 1150 1149 U610 554 6 = true := (and_t.mp ee889).1
theorem r240_0 : rightsC 71 360 PR240 1150 1056 U240 119 2091 414 [([], 4294967295)] = true := (and_t.mp ee889).2
theorem g290_388 : gapC PR290 1150 1138 U290 388 108 = true := by decide +kernel
theorem g249_0 : gapC PR249 1150 1001 U249 0 840 = true := by decide +kernel
end N7

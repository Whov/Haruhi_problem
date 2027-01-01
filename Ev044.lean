import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1149 : and (deadC 71 360 p964 U964 217 656) (and (deadC 71 360 p1000 U1000 217 656) (and (deadC 71 360 p792 U792 225 3597) (and (deadC 71 360 p815 U815 225 3597) (and (deadC 71 360 p1028 U1028 1 3684) (and (deadC 71 360 p883 U883 146 822) (and (deadC 71 360 p927 U927 146 822) (and (deadC 71 360 p963 U963 146 822) (and (deadC 71 360 p999 U999 146 822) (and (deadC 71 360 p688 U688 11 3045) (and (deadC 71 360 p1030 U1030 90 4888) (deadC 71 360 p640 U640 214 3768))))))))))) = true := by decide +kernel
theorem s964 : deadC 71 360 p964 U964 217 656 = true := (and_t.mp ee1149).1
theorem s1000 : deadC 71 360 p1000 U1000 217 656 = true := (and_t.mp (and_t.mp ee1149).2).1
theorem s792 : deadC 71 360 p792 U792 225 3597 = true := (and_t.mp (and_t.mp (and_t.mp ee1149).2).2).1
theorem s815 : deadC 71 360 p815 U815 225 3597 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1149).2).2).2).1
theorem s1028 : deadC 71 360 p1028 U1028 1 3684 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1149).2).2).2).2).1
theorem s883 : deadC 71 360 p883 U883 146 822 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1149).2).2).2).2).2).1
theorem s927 : deadC 71 360 p927 U927 146 822 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1149).2).2).2).2).2).2).1
theorem s963 : deadC 71 360 p963 U963 146 822 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1149).2).2).2).2).2).2).2).1
theorem s999 : deadC 71 360 p999 U999 146 822 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1149).2).2).2).2).2).2).2).2).1
theorem s688 : deadC 71 360 p688 U688 11 3045 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1149).2).2).2).2).2).2).2).2).2).1
theorem s1030 : deadC 71 360 p1030 U1030 90 4888 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1149).2).2).2).2).2).2).2).2).2).2).1
theorem s640 : deadC 71 360 p640 U640 214 3768 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1149).2).2).2).2).2).2).2).2).2).2).2
theorem ee804 : and (rightsC 71 360 PR588 1150 1010 U588 182 2102 3319 [([], 4294967295)]) (rightsC 71 360 PR139 1150 965 U139 190 2694 1742 [([], 4294967295)]) = true := by decide +kernel
theorem r588_0 : rightsC 71 360 PR588 1150 1010 U588 182 2102 3319 [([], 4294967295)] = true := (and_t.mp ee804).1
theorem r139_0 : rightsC 71 360 PR139 1150 965 U139 190 2694 1742 [([], 4294967295)] = true := (and_t.mp ee804).2
theorem ee710 : and (gapC PR225 1150 1142 U225 383 111) (smallC 136 71 360 1 true p354 [([], 4294967295)] PR354 1150 812 0 U354 172 4455 118676 4037) = true := by decide +kernel
theorem g225_383 : gapC PR225 1150 1142 U225 383 111 = true := (and_t.mp ee710).1
theorem s354 : smallC 136 71 360 1 true p354 [([], 4294967295)] PR354 1150 812 0 U354 172 4455 118676 4037 = true := (and_t.mp ee710).2
theorem g160_318 : gapC PR160 1150 1069 U160 318 408 = true := by decide +kernel
theorem g612_731 : gapC PR612 1150 1224 U612 731 109 = true := by decide +kernel
end N7

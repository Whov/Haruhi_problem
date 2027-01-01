import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1176 : and (deadC 71 360 p1054 U1054 143 1397) (and (deadC 71 360 p1077 U1077 143 1397) (and (deadC 71 360 p672 U672 11 2991) (and (deadC 71 360 p844 U844 35 704) (and (deadC 71 360 p899 U899 186 144) (and (deadC 71 360 p943 U943 186 144) (and (deadC 71 360 p979 U979 186 144) (and (deadC 71 360 p1015 U1015 186 144) (and (deadC 71 360 p738 U738 149 69) (and (deadC 71 360 p830 U830 190 4687) (and (deadC 71 360 p837 U837 190 4687) (deadC 71 360 p665 U665 11 2991))))))))))) = true := by decide +kernel
theorem s1054 : deadC 71 360 p1054 U1054 143 1397 = true := (and_t.mp ee1176).1
theorem s1077 : deadC 71 360 p1077 U1077 143 1397 = true := (and_t.mp (and_t.mp ee1176).2).1
theorem s672 : deadC 71 360 p672 U672 11 2991 = true := (and_t.mp (and_t.mp (and_t.mp ee1176).2).2).1
theorem s844 : deadC 71 360 p844 U844 35 704 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1176).2).2).2).1
theorem s899 : deadC 71 360 p899 U899 186 144 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1176).2).2).2).2).1
theorem s943 : deadC 71 360 p943 U943 186 144 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1176).2).2).2).2).2).1
theorem s979 : deadC 71 360 p979 U979 186 144 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1176).2).2).2).2).2).2).1
theorem s1015 : deadC 71 360 p1015 U1015 186 144 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1176).2).2).2).2).2).2).2).1
theorem s738 : deadC 71 360 p738 U738 149 69 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1176).2).2).2).2).2).2).2).2).1
theorem s830 : deadC 71 360 p830 U830 190 4687 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1176).2).2).2).2).2).2).2).2).2).1
theorem s837 : deadC 71 360 p837 U837 190 4687 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1176).2).2).2).2).2).2).2).2).2).2).1
theorem s665 : deadC 71 360 p665 U665 11 2991 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1176).2).2).2).2).2).2).2).2).2).2).2
theorem ee908 : and (gapC PR610 1150 1149 U610 174 8) (rightsC 71 360 PR546 1150 1007 U546 111 3051 4610 [([], 4294967295)]) = true := by decide +kernel
theorem g610_174 : gapC PR610 1150 1149 U610 174 8 = true := (and_t.mp ee908).1
theorem r546_0 : rightsC 71 360 PR546 1150 1007 U546 111 3051 4610 [([], 4294967295)] = true := (and_t.mp ee908).2
theorem ee682 : and (smallC 136 71 360 1 true p441 [([], 4294967295)] PR441 1150 953 0 U441 232 4690 133811 3993) (leftC 71 PR417 1150 1095 U417 1095 [] 2147483647) = true := by decide +kernel
theorem s441 : smallC 136 71 360 1 true p441 [([], 4294967295)] PR441 1150 953 0 U441 232 4690 133811 3993 = true := (and_t.mp ee682).1
theorem l417_0 : leftC 71 PR417 1150 1095 U417 1095 [] 2147483647 = true := (and_t.mp ee682).2
theorem g560_30 : gapC PR560 1150 1149 U560 30 30 = true := by decide +kernel
theorem g612_33 : gapC PR612 1150 1224 U612 33 19 = true := by decide +kernel
end N7

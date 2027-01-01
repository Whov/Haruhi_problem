import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1168 : and (deadC 71 360 p758 U758 111 2254) (and (deadC 71 360 p1059 U1059 151 733) (and (deadC 71 360 p1082 U1082 151 733) (and (deadC 71 360 p895 U895 218 4758) (and (deadC 71 360 p939 U939 218 4758) (and (deadC 71 360 p975 U975 218 4758) (and (deadC 71 360 p1011 U1011 218 4758) (and (deadC 71 360 p661 U661 262 679) (and (deadC 71 360 p771 U771 119 3042) (and (deadC 71 360 p623 U623 172 1960) (and (deadC 71 360 p825 U825 77 4970) (deadC 71 360 p832 U832 77 4970))))))))))) = true := by decide +kernel
theorem s758 : deadC 71 360 p758 U758 111 2254 = true := (and_t.mp ee1168).1
theorem s1059 : deadC 71 360 p1059 U1059 151 733 = true := (and_t.mp (and_t.mp ee1168).2).1
theorem s1082 : deadC 71 360 p1082 U1082 151 733 = true := (and_t.mp (and_t.mp (and_t.mp ee1168).2).2).1
theorem s895 : deadC 71 360 p895 U895 218 4758 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1168).2).2).2).1
theorem s939 : deadC 71 360 p939 U939 218 4758 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1168).2).2).2).2).1
theorem s975 : deadC 71 360 p975 U975 218 4758 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1168).2).2).2).2).2).1
theorem s1011 : deadC 71 360 p1011 U1011 218 4758 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1168).2).2).2).2).2).2).1
theorem s661 : deadC 71 360 p661 U661 262 679 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1168).2).2).2).2).2).2).2).1
theorem s771 : deadC 71 360 p771 U771 119 3042 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1168).2).2).2).2).2).2).2).2).1
theorem s623 : deadC 71 360 p623 U623 172 1960 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1168).2).2).2).2).2).2).2).2).2).1
theorem s825 : deadC 71 360 p825 U825 77 4970 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1168).2).2).2).2).2).2).2).2).2).2).1
theorem s832 : deadC 71 360 p832 U832 77 4970 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1168).2).2).2).2).2).2).2).2).2).2).2
theorem ee724 : and (rightsC 71 360 PR159 1150 1105 U159 182 2952 84 [([], 3758096383)]) (rightsC 71 360 PR101 1150 1043 U101 190 2338 1694 [([], 4294967295)]) = true := by decide +kernel
theorem r159_0 : rightsC 71 360 PR159 1150 1105 U159 182 2952 84 [([], 3758096383)] = true := (and_t.mp ee724).1
theorem r101_0 : rightsC 71 360 PR101 1150 1043 U101 190 2338 1694 [([], 4294967295)] = true := (and_t.mp ee724).2
theorem ee898 : and (smallC 136 71 360 1 true p573 [([], 4294967295)] PR573 1150 995 0 U573 111 4720 134619 4377) (rightsC 71 360 PR162 1150 1062 U162 119 2154 2654 [([], 4294967295)]) = true := by decide +kernel
theorem s573 : smallC 136 71 360 1 true p573 [([], 4294967295)] PR573 1150 995 0 U573 111 4720 134619 4377 = true := (and_t.mp ee898).1
theorem r162_0 : rightsC 71 360 PR162 1150 1062 U162 119 2154 2654 [([], 4294967295)] = true := (and_t.mp ee898).2
theorem g417_360 : gapC PR417 1150 1095 U417 360 346 = true := by decide +kernel
theorem g415_506 : gapC PR415 1150 1149 U415 506 54 = true := by decide +kernel
end N7

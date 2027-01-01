import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1164 : and (deadC 71 360 p856 U856 160 2998) (and (deadC 71 360 p1053 U1053 93 2509) (and (deadC 71 360 p1076 U1076 93 2509) (and (deadC 71 360 p696 U696 128 1832) (and (deadC 71 360 p714 U714 128 1832) (and (deadC 71 360 p865 U865 109 222) (and (deadC 71 360 p891 U891 97 512) (and (deadC 71 360 p935 U935 97 512) (and (deadC 71 360 p971 U971 97 512) (and (deadC 71 360 p1007 U1007 97 512) (and (deadC 71 360 p1072 U1072 209 4995) (deadC 71 360 p1095 U1095 209 4995))))))))))) = true := by decide +kernel
theorem s856 : deadC 71 360 p856 U856 160 2998 = true := (and_t.mp ee1164).1
theorem s1053 : deadC 71 360 p1053 U1053 93 2509 = true := (and_t.mp (and_t.mp ee1164).2).1
theorem s1076 : deadC 71 360 p1076 U1076 93 2509 = true := (and_t.mp (and_t.mp (and_t.mp ee1164).2).2).1
theorem s696 : deadC 71 360 p696 U696 128 1832 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1164).2).2).2).1
theorem s714 : deadC 71 360 p714 U714 128 1832 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1164).2).2).2).2).1
theorem s865 : deadC 71 360 p865 U865 109 222 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1164).2).2).2).2).2).1
theorem s891 : deadC 71 360 p891 U891 97 512 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1164).2).2).2).2).2).2).1
theorem s935 : deadC 71 360 p935 U935 97 512 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1164).2).2).2).2).2).2).2).1
theorem s971 : deadC 71 360 p971 U971 97 512 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1164).2).2).2).2).2).2).2).2).1
theorem s1007 : deadC 71 360 p1007 U1007 97 512 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1164).2).2).2).2).2).2).2).2).2).1
theorem s1072 : deadC 71 360 p1072 U1072 209 4995 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1164).2).2).2).2).2).2).2).2).2).2).1
theorem s1095 : deadC 71 360 p1095 U1095 209 4995 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1164).2).2).2).2).2).2).2).2).2).2).2
theorem ee748 : and (rightsC 71 360 PR607 1150 1108 U607 182 1681 3300 [([], 4294967295)]) (smallC 136 71 360 1 true p238 [([], 4093640703), ([26], 3758096383), ([26, 29], 3758096383), ([27], 3758096383), ([27, 29], 3758096383)] PR238 1012 617 0 U238 182 3444 114771 7287) = true := by decide +kernel
theorem r607_0 : rightsC 71 360 PR607 1150 1108 U607 182 1681 3300 [([], 4294967295)] = true := (and_t.mp ee748).1
theorem s238 : smallC 136 71 360 1 true p238 [([], 4093640703), ([26], 3758096383), ([26, 29], 3758096383), ([27], 3758096383), ([27, 29], 3758096383)] PR238 1012 617 0 U238 182 3444 114771 7287 = true := (and_t.mp ee748).2
theorem ee847 : and (rightsC 71 360 PR393 1150 1090 U393 90 2248 1760 [([], 4294967295)]) (rightsC 71 360 PR146 1150 1064 U146 190 2439 1694 [([], 4294967295)]) = true := by decide +kernel
theorem r393_0 : rightsC 71 360 PR393 1150 1090 U393 90 2248 1760 [([], 4294967295)] = true := (and_t.mp ee847).1
theorem r146_0 : rightsC 71 360 PR146 1150 1064 U146 190 2439 1694 [([], 4294967295)] = true := (and_t.mp ee847).2
theorem g335_0 : gapC PR335 1150 1085 U335 0 564 = true := by decide +kernel
theorem g365_434 : gapC PR365 1150 1096 U365 434 94 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1181 : and (deadC 71 360 p1091 U1091 162 1175) (and (deadC 71 360 p636 U636 9 3811) (and (deadC 71 360 p755 U755 9 2083) (and (deadC 71 360 p873 U873 19 3038) (and (deadC 71 360 p1057 U1057 122 4853) (and (deadC 71 360 p1080 U1080 122 4853) (and (deadC 71 360 p898 U898 115 3630) (and (deadC 71 360 p942 U942 115 3630) (and (deadC 71 360 p978 U978 115 3630) (and (deadC 71 360 p1014 U1014 115 3630) (and (deadC 71 360 p1029 U1029 43 536) (deadC 71 360 p1066 U1066 41 2409))))))))))) = true := by decide +kernel
theorem s1091 : deadC 71 360 p1091 U1091 162 1175 = true := (and_t.mp ee1181).1
theorem s636 : deadC 71 360 p636 U636 9 3811 = true := (and_t.mp (and_t.mp ee1181).2).1
theorem s755 : deadC 71 360 p755 U755 9 2083 = true := (and_t.mp (and_t.mp (and_t.mp ee1181).2).2).1
theorem s873 : deadC 71 360 p873 U873 19 3038 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1181).2).2).2).1
theorem s1057 : deadC 71 360 p1057 U1057 122 4853 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1181).2).2).2).2).1
theorem s1080 : deadC 71 360 p1080 U1080 122 4853 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1181).2).2).2).2).2).1
theorem s898 : deadC 71 360 p898 U898 115 3630 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1181).2).2).2).2).2).2).1
theorem s942 : deadC 71 360 p942 U942 115 3630 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1181).2).2).2).2).2).2).2).1
theorem s978 : deadC 71 360 p978 U978 115 3630 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1181).2).2).2).2).2).2).2).2).1
theorem s1014 : deadC 71 360 p1014 U1014 115 3630 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1181).2).2).2).2).2).2).2).2).2).1
theorem s1029 : deadC 71 360 p1029 U1029 43 536 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1181).2).2).2).2).2).2).2).2).2).2).1
theorem s1066 : deadC 71 360 p1066 U1066 41 2409 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1181).2).2).2).2).2).2).2).2).2).2).2
theorem ee667 : and (smallC 136 71 360 1 true p95 [([], 4294967295)] PR95 1150 1119 0 U95 140 4154 134442 2378) (leftC 71 PR435 1150 1083 U435 1083 [] 2147483647) = true := by decide +kernel
theorem s95 : smallC 136 71 360 1 true p95 [([], 4294967295)] PR95 1150 1119 0 U95 140 4154 134442 2378 = true := (and_t.mp ee667).1
theorem l435_0 : leftC 71 PR435 1150 1083 U435 1083 [] 2147483647 = true := (and_t.mp ee667).2
theorem ee917 : and (gapC PR275 1150 1071 U275 395 445) (rightsC 71 360 PR458 1150 1042 U458 169 1982 3974 [([], 4294967295)]) = true := by decide +kernel
theorem g275_395 : gapC PR275 1150 1071 U275 395 445 = true := (and_t.mp ee917).1
theorem r458_0 : rightsC 71 360 PR458 1150 1042 U458 169 1982 3974 [([], 4294967295)] = true := (and_t.mp ee917).2
theorem g586_0 : gapC PR586 1150 1040 U586 0 839 = true := by decide +kernel
theorem g543_235 : gapC PR543 1150 1058 U543 235 259 = true := by decide +kernel
end N7

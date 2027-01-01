import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1156 : and (deadC 71 360 p913 U913 17 3534) (and (deadC 71 360 p630 U630 177 2826) (and (deadC 71 360 p850 U850 17 3463) (and (deadC 71 360 p890 U890 115 510) (and (deadC 71 360 p934 U934 115 510) (and (deadC 71 360 p970 U970 115 510) (and (deadC 71 360 p1006 U1006 115 510) (and (deadC 71 360 p645 U645 111 4646) (and (deadC 71 360 p647 U647 111 4646) (and (deadC 71 360 p705 U705 257 3678) (and (deadC 71 360 p723 U723 257 3678) (deadC 71 360 p619 U619 172 2680))))))))))) = true := by decide +kernel
theorem s913 : deadC 71 360 p913 U913 17 3534 = true := (and_t.mp ee1156).1
theorem s630 : deadC 71 360 p630 U630 177 2826 = true := (and_t.mp (and_t.mp ee1156).2).1
theorem s850 : deadC 71 360 p850 U850 17 3463 = true := (and_t.mp (and_t.mp (and_t.mp ee1156).2).2).1
theorem s890 : deadC 71 360 p890 U890 115 510 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1156).2).2).2).1
theorem s934 : deadC 71 360 p934 U934 115 510 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1156).2).2).2).2).1
theorem s970 : deadC 71 360 p970 U970 115 510 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1156).2).2).2).2).2).1
theorem s1006 : deadC 71 360 p1006 U1006 115 510 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1156).2).2).2).2).2).2).1
theorem s645 : deadC 71 360 p645 U645 111 4646 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1156).2).2).2).2).2).2).2).1
theorem s647 : deadC 71 360 p647 U647 111 4646 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1156).2).2).2).2).2).2).2).2).1
theorem s705 : deadC 71 360 p705 U705 257 3678 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1156).2).2).2).2).2).2).2).2).2).1
theorem s723 : deadC 71 360 p723 U723 257 3678 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1156).2).2).2).2).2).2).2).2).2).2).1
theorem s619 : deadC 71 360 p619 U619 172 2680 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1156).2).2).2).2).2).2).2).2).2).2).2
theorem ee548 : and (gapC PR477 1150 1067 U477 0 152) (rightsC 71 360 PR416 1150 1149 U416 111 1441 2480 [([], 4294967295)]) = true := by decide +kernel
theorem g477_0 : gapC PR477 1150 1067 U477 0 152 = true := (and_t.mp ee548).1
theorem r416_0 : rightsC 71 360 PR416 1150 1149 U416 111 1441 2480 [([], 4294967295)] = true := (and_t.mp ee548).2
theorem ee948 : and (rightsC 71 360 PR170 1150 1147 U170 169 1637 391 [([], 4294967295)]) (gapC PR610 1150 1149 U610 469 17) = true := by decide +kernel
theorem r170_0 : rightsC 71 360 PR170 1150 1147 U170 169 1637 391 [([], 4294967295)] = true := (and_t.mp ee948).1
theorem g610_469 : gapC PR610 1150 1149 U610 469 17 = true := (and_t.mp ee948).2
theorem g503_0 : gapC PR503 1150 1077 U503 0 564 = true := by decide +kernel
theorem g363_251 : gapC PR363 1150 1149 U363 251 39 = true := by decide +kernel
end N7

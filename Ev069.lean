import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1174 : and (deadC 71 360 p1071 U1071 99 3475) (and (deadC 71 360 p1094 U1094 99 3475) (and (deadC 71 360 p678 U678 69 4727) (and (deadC 71 360 p684 U684 69 4727) (and (deadC 71 360 p868 U868 109 589) (and (deadC 71 360 p870 U870 17 2984) (and (deadC 71 360 p858 U858 238 4052) (and (deadC 71 360 p869 U869 17 2924) (and (deadC 71 360 p669 U669 1 431) (and (deadC 71 360 p841 U841 35 680) (and (deadC 71 360 p900 U900 44 3473) (deadC 71 360 p944 U944 44 3473))))))))))) = true := by decide +kernel
theorem s1071 : deadC 71 360 p1071 U1071 99 3475 = true := (and_t.mp ee1174).1
theorem s1094 : deadC 71 360 p1094 U1094 99 3475 = true := (and_t.mp (and_t.mp ee1174).2).1
theorem s678 : deadC 71 360 p678 U678 69 4727 = true := (and_t.mp (and_t.mp (and_t.mp ee1174).2).2).1
theorem s684 : deadC 71 360 p684 U684 69 4727 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1174).2).2).2).1
theorem s868 : deadC 71 360 p868 U868 109 589 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1174).2).2).2).2).1
theorem s870 : deadC 71 360 p870 U870 17 2984 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1174).2).2).2).2).2).1
theorem s858 : deadC 71 360 p858 U858 238 4052 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1174).2).2).2).2).2).2).1
theorem s869 : deadC 71 360 p869 U869 17 2924 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1174).2).2).2).2).2).2).2).1
theorem s669 : deadC 71 360 p669 U669 1 431 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1174).2).2).2).2).2).2).2).2).1
theorem s841 : deadC 71 360 p841 U841 35 680 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1174).2).2).2).2).2).2).2).2).2).1
theorem s900 : deadC 71 360 p900 U900 44 3473 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1174).2).2).2).2).2).2).2).2).2).2).1
theorem s944 : deadC 71 360 p944 U944 44 3473 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1174).2).2).2).2).2).2).2).2).2).2).2
theorem ee752 : and (smallC 136 71 360 1 true p157 [([], 4294967295)] PR157 1150 990 0 U157 98 1056 132150 2241) (gapC PR96 1150 1075 U96 653 187) = true := by decide +kernel
theorem s157 : smallC 136 71 360 1 true p157 [([], 4294967295)] PR157 1150 990 0 U157 98 1056 132150 2241 = true := (and_t.mp ee752).1
theorem g96_653 : gapC PR96 1150 1075 U96 653 187 = true := (and_t.mp ee752).2
theorem ee1107 : and (rightsC 71 360 PR349 1150 1075 U349 211 2012 1281 [([], 4294967295)]) (gapC PR66 1150 1068 U66 468 372) = true := by decide +kernel
theorem r349_0 : rightsC 71 360 PR349 1150 1075 U349 211 2012 1281 [([], 4294967295)] = true := (and_t.mp ee1107).1
theorem g66_468 : gapC PR66 1150 1068 U66 468 372 = true := (and_t.mp ee1107).2
theorem g349_0 : gapC PR349 1150 1075 U349 0 536 = true := by decide +kernel
theorem s541 : smallC 136 71 360 1 true p541 [([], 4294967295)] PR541 1150 1063 0 U541 190 4687 133007 2607 = true := by decide +kernel
end N7

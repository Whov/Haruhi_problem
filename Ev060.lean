import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1165 : and (deadC 71 360 p847 U847 14 644) (and (deadC 71 360 p782 U782 22 4547) (and (deadC 71 360 p805 U805 22 4547) (and (deadC 71 360 p643 U643 62 2306) (and (deadC 71 360 p775 U775 43 4463) (and (deadC 71 360 p798 U798 43 4463) (and (deadC 71 360 p620 U620 96 4898) (and (deadC 71 360 p851 U851 7 4541) (and (deadC 71 360 p914 U914 7 1658) (and (deadC 71 360 p676 U676 11 3105) (and (deadC 71 360 p682 U682 11 3105) (deadC 71 360 p763 U763 111 2240))))))))))) = true := by decide +kernel
theorem s847 : deadC 71 360 p847 U847 14 644 = true := (and_t.mp ee1165).1
theorem s782 : deadC 71 360 p782 U782 22 4547 = true := (and_t.mp (and_t.mp ee1165).2).1
theorem s805 : deadC 71 360 p805 U805 22 4547 = true := (and_t.mp (and_t.mp (and_t.mp ee1165).2).2).1
theorem s643 : deadC 71 360 p643 U643 62 2306 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1165).2).2).2).1
theorem s775 : deadC 71 360 p775 U775 43 4463 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1165).2).2).2).2).1
theorem s798 : deadC 71 360 p798 U798 43 4463 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1165).2).2).2).2).2).1
theorem s620 : deadC 71 360 p620 U620 96 4898 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1165).2).2).2).2).2).2).1
theorem s851 : deadC 71 360 p851 U851 7 4541 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1165).2).2).2).2).2).2).2).1
theorem s914 : deadC 71 360 p914 U914 7 1658 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1165).2).2).2).2).2).2).2).2).1
theorem s676 : deadC 71 360 p676 U676 11 3105 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1165).2).2).2).2).2).2).2).2).2).1
theorem s682 : deadC 71 360 p682 U682 11 3105 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1165).2).2).2).2).2).2).2).2).2).2).1
theorem s763 : deadC 71 360 p763 U763 111 2240 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1165).2).2).2).2).2).2).2).2).2).2).2
theorem ee907 : and (gapC PR81 1066 1064 U81 410 430) (smallC 136 71 360 1 true p49 [([], 4294967295)] PR49 1150 934 0 U49 206 3182 125680 2905) = true := by decide +kernel
theorem g81_410 : gapC PR81 1066 1064 U81 410 430 = true := (and_t.mp ee907).1
theorem s49 : smallC 136 71 360 1 true p49 [([], 4294967295)] PR49 1150 934 0 U49 206 3182 125680 2905 = true := (and_t.mp ee907).2
theorem ee626 : and (gapC PR560 1150 1149 U560 134 46) (gapC PR92 1150 1062 U92 773 67) = true := by decide +kernel
theorem g560_134 : gapC PR560 1150 1149 U560 134 46 = true := (and_t.mp ee626).1
theorem g92_773 : gapC PR92 1150 1062 U92 773 67 = true := (and_t.mp ee626).2
theorem g211_183 : gapC PR211 1090 1082 U211 183 210 = true := by decide +kernel
theorem r215_2 : rightsC 71 360 PR215 1066 1065 U215 324 1335 386 [([26, 29, 29, 27], 4294967295), ([26], 3758096383)] = true := by decide +kernel
end N7

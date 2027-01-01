import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1163 : and (deadC 71 360 p644 U644 1 1932) (and (deadC 71 360 p752 U752 101 4948) (and (deadC 71 360 p614 U614 19 3949) (and (deadC 71 360 p615 U615 19 3949) (and (deadC 71 360 p695 U695 57 168) (and (deadC 71 360 p713 U713 57 168) (and (deadC 71 360 p654 U654 12 4190) (and (deadC 71 360 p784 U784 164 3929) (and (deadC 71 360 p807 U807 164 3929) (and (deadC 71 360 p785 U785 1 4541) (and (deadC 71 360 p808 U808 1 4541) (deadC 71 360 p917 U917 160 2924))))))))))) = true := by decide +kernel
theorem s644 : deadC 71 360 p644 U644 1 1932 = true := (and_t.mp ee1163).1
theorem s752 : deadC 71 360 p752 U752 101 4948 = true := (and_t.mp (and_t.mp ee1163).2).1
theorem s614 : deadC 71 360 p614 U614 19 3949 = true := (and_t.mp (and_t.mp (and_t.mp ee1163).2).2).1
theorem s615 : deadC 71 360 p615 U615 19 3949 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1163).2).2).2).1
theorem s695 : deadC 71 360 p695 U695 57 168 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1163).2).2).2).2).1
theorem s713 : deadC 71 360 p713 U713 57 168 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1163).2).2).2).2).2).1
theorem s654 : deadC 71 360 p654 U654 12 4190 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1163).2).2).2).2).2).2).1
theorem s784 : deadC 71 360 p784 U784 164 3929 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1163).2).2).2).2).2).2).2).1
theorem s807 : deadC 71 360 p807 U807 164 3929 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1163).2).2).2).2).2).2).2).2).1
theorem s785 : deadC 71 360 p785 U785 1 4541 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1163).2).2).2).2).2).2).2).2).2).1
theorem s808 : deadC 71 360 p808 U808 1 4541 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1163).2).2).2).2).2).2).2).2).2).2).1
theorem s917 : deadC 71 360 p917 U917 160 2924 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1163).2).2).2).2).2).2).2).2).2).2).2
theorem ee733 : and (smallC 136 71 360 1 true p200 [([], 4294967295)] PR200 1066 1052 0 U200 48 536 122473 3302) (smallC 136 71 360 1 true p411 [([], 4294967295)] PR411 1150 786 0 U411 214 4973 122304 2683) = true := by decide +kernel
theorem s200 : smallC 136 71 360 1 true p200 [([], 4294967295)] PR200 1066 1052 0 U200 48 536 122473 3302 = true := (and_t.mp ee733).1
theorem s411 : smallC 136 71 360 1 true p411 [([], 4294967295)] PR411 1150 786 0 U411 214 4973 122304 2683 = true := (and_t.mp ee733).2
theorem ee1027 : and (leftC 71 PR416 1150 1149 U416 1149 [] 2147483647) (gapC PR123 1150 1008 U123 533 307) = true := by decide +kernel
theorem l416_0 : leftC 71 PR416 1150 1149 U416 1149 [] 2147483647 = true := (and_t.mp ee1027).1
theorem g123_533 : gapC PR123 1150 1008 U123 533 307 = true := (and_t.mp ee1027).2
theorem g595_0 : gapC PR595 1150 981 U595 0 677 = true := by decide +kernel
theorem g313_314 : gapC PR313 1150 1149 U313 314 132 = true := by decide +kernel
end N7

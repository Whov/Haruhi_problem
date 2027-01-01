import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1146 : and (deadC 71 360 p1042 U1042 219 4981) (and (deadC 71 360 p1049 U1049 219 4981) (and (deadC 71 360 p818 U818 11 3167) (and (deadC 71 360 p826 U826 48 3786) (and (deadC 71 360 p833 U833 48 3786) (and (deadC 71 360 p827 U827 98 3339) (and (deadC 71 360 p834 U834 98 3339) (and (deadC 71 360 p634 U634 19 2038) (and (deadC 71 360 p907 U907 191 1677) (and (deadC 71 360 p951 U951 191 1677) (and (deadC 71 360 p987 U987 191 1677) (deadC 71 360 p1023 U1023 191 1677))))))))))) = true := by decide +kernel
theorem s1042 : deadC 71 360 p1042 U1042 219 4981 = true := (and_t.mp ee1146).1
theorem s1049 : deadC 71 360 p1049 U1049 219 4981 = true := (and_t.mp (and_t.mp ee1146).2).1
theorem s818 : deadC 71 360 p818 U818 11 3167 = true := (and_t.mp (and_t.mp (and_t.mp ee1146).2).2).1
theorem s826 : deadC 71 360 p826 U826 48 3786 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1146).2).2).2).1
theorem s833 : deadC 71 360 p833 U833 48 3786 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1146).2).2).2).2).1
theorem s827 : deadC 71 360 p827 U827 98 3339 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1146).2).2).2).2).2).1
theorem s834 : deadC 71 360 p834 U834 98 3339 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1146).2).2).2).2).2).2).1
theorem s634 : deadC 71 360 p634 U634 19 2038 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1146).2).2).2).2).2).2).2).1
theorem s907 : deadC 71 360 p907 U907 191 1677 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1146).2).2).2).2).2).2).2).2).1
theorem s951 : deadC 71 360 p951 U951 191 1677 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1146).2).2).2).2).2).2).2).2).2).1
theorem s987 : deadC 71 360 p987 U987 191 1677 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1146).2).2).2).2).2).2).2).2).2).2).1
theorem s1023 : deadC 71 360 p1023 U1023 191 1677 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1146).2).2).2).2).2).2).2).2).2).2).2
theorem ee944 : and (gapC PR78 1150 1147 U78 510 330) (rightsC 71 360 PR156 1150 1005 U156 182 2919 3052 [([], 4294967295)]) = true := by decide +kernel
theorem g78_510 : gapC PR78 1150 1147 U78 510 330 = true := (and_t.mp ee944).1
theorem r156_0 : rightsC 71 360 PR156 1150 1005 U156 182 2919 3052 [([], 4294967295)] = true := (and_t.mp ee944).2
theorem ee850 : and (smallC 136 71 360 1 true p16 [([], 4294967295)] PR16 970 846 0 U16 140 420 112033 3274) (smallC 136 71 360 1 true p143 [([], 4294967295)] PR143 982 807 0 U143 43 1518 105498 3330) = true := by decide +kernel
theorem s16 : smallC 136 71 360 1 true p16 [([], 4294967295)] PR16 970 846 0 U16 140 420 112033 3274 = true := (and_t.mp ee850).1
theorem s143 : smallC 136 71 360 1 true p143 [([], 4294967295)] PR143 982 807 0 U143 43 1518 105498 3330 = true := (and_t.mp ee850).2
theorem g92_350 : gapC PR92 1150 1062 U92 350 423 = true := by decide +kernel
theorem g468_374 : gapC PR468 1150 1097 U468 374 132 = true := by decide +kernel
end N7

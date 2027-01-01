import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee96 : and (gapC PR116 1150 1029 U116 0 549) (leftC 71 PR376 1150 987 U376 987 [] 2147483647) = true := by decide +kernel
theorem g116_0 : gapC PR116 1150 1029 U116 0 549 = true := (and_t.mp ee96).1
theorem l376_0 : leftC 71 PR376 1150 987 U376 987 [] 2147483647 = true := (and_t.mp ee96).2
theorem ee476 : and (gapC PR560 1150 1149 U560 200 52) (leftC 71 PR422 1150 971 U422 971 [] 2147483647) = true := by decide +kernel
theorem g560_200 : gapC PR560 1150 1149 U560 200 52 = true := (and_t.mp ee476).1
theorem l422_0 : leftC 71 PR422 1150 971 U422 971 [] 2147483647 = true := (and_t.mp ee476).2
theorem ee962 : and (gapP PR610 1150 1149 U610 486 4 [29, 29] 2147483647) (smallC 136 71 360 1 true p563 [([], 4294967295)] PR563 1150 940 0 U563 177 4936 126999 3892) = true := by decide +kernel
theorem g610_486_4_2 : gapP PR610 1150 1149 U610 486 4 [29, 29] 2147483647 = true := (and_t.mp ee962).1
theorem s563 : smallC 136 71 360 1 true p563 [([], 4294967295)] PR563 1150 940 0 U563 177 4936 126999 3892 = true := (and_t.mp ee962).2
theorem ee894 : and (smallC 136 71 360 1 true p237 [([], 4294967295)] PR237 1150 989 0 U237 140 535 133587 3103) (leftC 71 PR496 982 981 U496 981 [] 2147483647) = true := by decide +kernel
theorem s237 : smallC 136 71 360 1 true p237 [([], 4294967295)] PR237 1150 989 0 U237 140 535 133587 3103 = true := (and_t.mp ee894).1
theorem l496_0 : leftC 71 PR496 982 981 U496 981 [] 2147483647 = true := (and_t.mp ee894).2
theorem g288_0 : gapC PR288 1150 1073 U288 0 398 = true := by decide +kernel
end N7

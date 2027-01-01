import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1132 : and (gapC PR156 1150 1005 U156 549 291) (and (rightsC 71 360 PR473 1150 1021 U473 40 2651 512 [([], 4294967295)]) (and (rightsC 71 360 PR520 1150 1042 U520 111 2486 3207 [([], 4294967295)]) (smallC 136 71 360 1 true p557 [([], 4294967295)] PR557 988 686 0 U557 111 1073 111842 7405))) = true := by decide +kernel
theorem g156_549 : gapC PR156 1150 1005 U156 549 291 = true := (and_t.mp ee1132).1
theorem r473_0 : rightsC 71 360 PR473 1150 1021 U473 40 2651 512 [([], 4294967295)] = true := (and_t.mp (and_t.mp ee1132).2).1
theorem r520_0 : rightsC 71 360 PR520 1150 1042 U520 111 2486 3207 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp ee1132).2).2).1
theorem s557 : smallC 136 71 360 1 true p557 [([], 4294967295)] PR557 988 686 0 U557 111 1073 111842 7405 = true := (and_t.mp (and_t.mp (and_t.mp ee1132).2).2).2
theorem ee640 : and (gapC PR534 1150 939 U534 0 840) (leftC 71 PR499 1150 1020 U499 1020 [] 2147483647) = true := by decide +kernel
theorem g534_0 : gapC PR534 1150 939 U534 0 840 = true := (and_t.mp ee640).1
theorem l499_0 : leftC 71 PR499 1150 1020 U499 1020 [] 2147483647 = true := (and_t.mp ee640).2
theorem ee866 : and (gapC PR61 1150 1148 U61 62 90) (smallC 136 71 360 1 true p79 [([], 4294967295)] PR79 1090 927 0 U79 119 3434 121537 6921) = true := by decide +kernel
theorem g61_62 : gapC PR61 1150 1148 U61 62 90 = true := (and_t.mp ee866).1
theorem s79 : smallC 136 71 360 1 true p79 [([], 4294967295)] PR79 1090 927 0 U79 119 3434 121537 6921 = true := (and_t.mp ee866).2
theorem g457_0 : gapC PR457 1150 1068 U457 0 590 = true := by decide +kernel
theorem g436_0 : gapC PR436 1150 1149 U436 0 60 = true := by decide +kernel
end N7

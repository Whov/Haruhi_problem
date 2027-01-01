import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee838 : and (smallC 136 71 360 1 true p185 [([], 4294967295)] PR185 766 729 0 U185 148 2498 85821 2999) (rightsC 71 360 PR172 1150 1011 U172 169 1895 390 [([], 4294967295)]) = true := by decide +kernel
theorem s185 : smallC 136 71 360 1 true p185 [([], 4294967295)] PR185 766 729 0 U185 148 2498 85821 2999 = true := (and_t.mp ee838).1
theorem r172_0 : rightsC 71 360 PR172 1150 1011 U172 169 1895 390 [([], 4294967295)] = true := (and_t.mp ee838).2
theorem ee686 : and (gapC PR215 1066 1065 U215 552 2) (gapC PR603 1066 952 U603 750 90) = true := by decide +kernel
theorem g215_552 : gapC PR215 1066 1065 U215 552 2 = true := (and_t.mp ee686).1
theorem g603_750 : gapC PR603 1066 952 U603 750 90 = true := (and_t.mp ee686).2
theorem ee1067 : and (gapC PR311 1150 1114 U311 422 418) (rightsC 71 360 PR124 1150 1146 U124 232 2068 294 [([], 4160749567)]) = true := by decide +kernel
theorem g311_422 : gapC PR311 1150 1114 U311 422 418 = true := (and_t.mp ee1067).1
theorem r124_1 : rightsC 71 360 PR124 1150 1146 U124 232 2068 294 [([], 4160749567)] = true := (and_t.mp ee1067).2
theorem ee674 : and (gapC PR468 1150 1097 U468 0 122) (smallC 136 71 360 1 true p556 [([], 4294967295)] PR556 1066 791 0 U556 283 273 96004 1794) = true := by decide +kernel
theorem g468_0 : gapC PR468 1150 1097 U468 0 122 = true := (and_t.mp ee674).1
theorem s556 : smallC 136 71 360 1 true p556 [([], 4294967295)] PR556 1066 791 0 U556 283 273 96004 1794 = true := (and_t.mp ee674).2
theorem g612_324 : gapC PR612 1150 1224 U612 324 14 = true := by decide +kernel
end N7

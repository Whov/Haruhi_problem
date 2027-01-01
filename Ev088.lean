import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1129 : and (smallC 136 71 360 1 true p129 [([], 4294967295)] PR129 1066 965 0 U129 114 3038 116024 2202) (and (gapC PR431 1150 1070 U431 530 310) (and (gapC PR116 1150 1029 U116 549 291) (rightsC 71 360 PR597 1150 1041 U597 161 2524 420 [([], 4294967295)]))) = true := by decide +kernel
theorem s129 : smallC 136 71 360 1 true p129 [([], 4294967295)] PR129 1066 965 0 U129 114 3038 116024 2202 = true := (and_t.mp ee1129).1
theorem g431_530 : gapC PR431 1150 1070 U431 530 310 = true := (and_t.mp (and_t.mp ee1129).2).1
theorem g116_549 : gapC PR116 1150 1029 U116 549 291 = true := (and_t.mp (and_t.mp (and_t.mp ee1129).2).2).1
theorem r597_0 : rightsC 71 360 PR597 1150 1041 U597 161 2524 420 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp ee1129).2).2).2
theorem ee1002 : and (gapC PR228 1150 1025 U228 422 418) (smallC 136 71 360 1 true p226 [([], 4294967295)] PR226 1150 990 0 U226 190 4638 130738 4803) = true := by decide +kernel
theorem g228_422 : gapC PR228 1150 1025 U228 422 418 = true := (and_t.mp ee1002).1
theorem s226 : smallC 136 71 360 1 true p226 [([], 4294967295)] PR226 1150 990 0 U226 190 4638 130738 4803 = true := (and_t.mp ee1002).2
theorem ee552 : and (gapC PR197 1150 1086 U197 0 624) (gapP PR215 1066 1065 U215 152 4 [29, 29, 29, 27, 29] 1610612735) = true := by decide +kernel
theorem g197_0 : gapC PR197 1150 1086 U197 0 624 = true := (and_t.mp ee552).1
theorem g215_152_4_5 : gapP PR215 1066 1065 U215 152 4 [29, 29, 29, 27, 29] 1610612735 = true := (and_t.mp ee552).2
theorem g514_0 : gapC PR514 1150 1041 U514 0 563 = true := by decide +kernel
theorem g467_0 : gapC PR467 1150 1149 U467 0 68 = true := by decide +kernel
end N7

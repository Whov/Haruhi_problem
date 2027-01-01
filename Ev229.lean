import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1043 : and (smallC 136 71 360 1 true p3 [([], 4294967295)] PR3 982 979 0 U3 156 2168 107689 3275) (smallC 136 71 360 1 true p480 [([], 4294967295)] PR480 1090 857 0 U480 119 4160 125869 2519) = true := by decide +kernel
theorem s3 : smallC 136 71 360 1 true p3 [([], 4294967295)] PR3 982 979 0 U3 156 2168 107689 3275 = true := (and_t.mp ee1043).1
theorem s480 : smallC 136 71 360 1 true p480 [([], 4294967295)] PR480 1090 857 0 U480 119 4160 125869 2519 = true := (and_t.mp ee1043).2
theorem ee186 : and (gapC PR256 1150 1085 U256 318 234) (gapC PR586 1150 1040 U586 839 1) = true := by decide +kernel
theorem g256_318 : gapC PR256 1150 1085 U256 318 234 = true := (and_t.mp ee186).1
theorem g586_839 : gapC PR586 1150 1040 U586 839 1 = true := (and_t.mp ee186).2
theorem ee966 : and (smallC 136 71 360 1 true p73 [([], 4294967295)] PR73 1150 981 0 U73 169 2006 132313 2069) (rightsC 71 360 PR180 1150 1038 U180 111 2837 1450 [([], 4294967295)]) = true := by decide +kernel
theorem s73 : smallC 136 71 360 1 true p73 [([], 4294967295)] PR73 1150 981 0 U73 169 2006 132313 2069 = true := (and_t.mp ee966).1
theorem r180_0 : rightsC 71 360 PR180 1150 1038 U180 111 2837 1450 [([], 4294967295)] = true := (and_t.mp ee966).2
theorem ee1110 : and (rightsC 71 360 PR467 1150 1149 U467 182 1207 1734 [([23], 4294967295)]) (smallC 136 71 360 1 true p558 [([], 4294967295)] PR558 1150 873 0 U558 111 353 134472 4402) = true := by decide +kernel
theorem r467_2 : rightsC 71 360 PR467 1150 1149 U467 182 1207 1734 [([23], 4294967295)] = true := (and_t.mp ee1110).1
theorem s558 : smallC 136 71 360 1 true p558 [([], 4294967295)] PR558 1150 873 0 U558 111 353 134472 4402 = true := (and_t.mp ee1110).2
theorem g94_318 : gapC PR94 1150 1148 U94 318 357 = true := by decide +kernel
end N7

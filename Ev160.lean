import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee979 : and (rightsC 71 360 PR217 1150 1149 U217 111 1159 1250 [([], 3749707743)]) (gapC PR496 982 981 U496 560 280) = true := by decide +kernel
theorem r217_1 : rightsC 71 360 PR217 1150 1149 U217 111 1159 1250 [([], 3749707743)] = true := (and_t.mp ee979).1
theorem g496_560 : gapC PR496 982 981 U496 560 280 = true := (and_t.mp ee979).2
theorem ee1039 : and (gapC PR539 1150 1052 U539 401 439) (rightsC 71 360 PR272 1150 1091 U272 190 4674 564 [([], 4294967295)]) = true := by decide +kernel
theorem g539_401 : gapC PR539 1150 1052 U539 401 439 = true := (and_t.mp ee1039).1
theorem r272_0 : rightsC 71 360 PR272 1150 1091 U272 190 4674 564 [([], 4294967295)] = true := (and_t.mp ee1039).2
theorem ee861 : and (rightsC 71 360 PR128 1066 1015 U128 198 2945 4106 [([29], 4160749567), ([], 3623878655), ([27], 3758096383)]) (smallC 136 71 360 1 true p337 [([], 4294967295)] PR337 1090 934 0 U337 119 3434 121318 7147) = true := by decide +kernel
theorem r128_0 : rightsC 71 360 PR128 1066 1015 U128 198 2945 4106 [([29], 4160749567), ([], 3623878655), ([27], 3758096383)] = true := (and_t.mp ee861).1
theorem s337 : smallC 136 71 360 1 true p337 [([], 4294967295)] PR337 1090 934 0 U337 119 3434 121318 7147 = true := (and_t.mp ee861).2
theorem ee895 : and (smallC 136 71 360 1 true p568 [([], 4294967295)] PR568 1150 1021 0 U568 119 62 133703 1869) (smallC 136 71 360 1 true p390 [([], 4294967295)] PR390 1150 764 0 U390 177 2193 128298 2417) = true := by decide +kernel
theorem s568 : smallC 136 71 360 1 true p568 [([], 4294967295)] PR568 1150 1021 0 U568 119 62 133703 1869 = true := (and_t.mp ee895).1
theorem s390 : smallC 136 71 360 1 true p390 [([], 4294967295)] PR390 1150 764 0 U390 177 2193 128298 2417 = true := (and_t.mp ee895).2
theorem g136_314 : gapC PR136 1150 1108 U136 314 165 = true := by decide +kernel
end N7

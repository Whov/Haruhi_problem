import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee310 : and (gapC PR364 1150 1147 U364 176 115) (leftC 71 PR223 1150 1085 U223 1085 [] 2147483647) = true := by decide +kernel
theorem g364_176 : gapC PR364 1150 1147 U364 176 115 = true := (and_t.mp ee310).1
theorem l223_0 : leftC 71 PR223 1150 1085 U223 1085 [] 2147483647 = true := (and_t.mp ee310).2
theorem ee657 : and (gapC PR415 1150 1149 U415 60 84) (gapC PR597 1150 1041 U597 737 103) = true := by decide +kernel
theorem g415_60 : gapC PR415 1150 1149 U415 60 84 = true := (and_t.mp ee657).1
theorem g597_737 : gapC PR597 1150 1041 U597 737 103 = true := (and_t.mp ee657).2
theorem ee642 : and (gapC PR415 1150 1149 U415 560 280) (leftC 71 PR319 1150 1081 U319 1081 [] 2147483647) = true := by decide +kernel
theorem g415_560 : gapC PR415 1150 1149 U415 560 280 = true := (and_t.mp ee642).1
theorem l319_0 : leftC 71 PR319 1150 1081 U319 1081 [] 2147483647 = true := (and_t.mp ee642).2
theorem ee1054 : and (rightsC 71 360 PR257 1150 1070 U257 119 3059 48 [([], 4294967295)]) (smallC 136 71 360 1 true p538 [([], 4294967295)] PR538 1150 918 0 U538 169 3678 131424 2895) = true := by decide +kernel
theorem r257_0 : rightsC 71 360 PR257 1150 1070 U257 119 3059 48 [([], 4294967295)] = true := (and_t.mp ee1054).1
theorem s538 : smallC 136 71 360 1 true p538 [([], 4294967295)] PR538 1150 918 0 U538 169 3678 131424 2895 = true := (and_t.mp ee1054).2
theorem g166_300 : gapC PR166 1150 1147 U166 300 146 = true := by decide +kernel
end N7

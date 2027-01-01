import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee909 : and (gapC PR610 1150 1149 U610 209 43) (rightsC 71 360 PR422 1150 971 U422 111 2345 3036 [([], 4294967295)]) = true := by decide +kernel
theorem g610_209 : gapC PR610 1150 1149 U610 209 43 = true := (and_t.mp ee909).1
theorem r422_0 : rightsC 71 360 PR422 1150 971 U422 111 2345 3036 [([], 4294967295)] = true := (and_t.mp ee909).2
theorem ee747 : and (smallC 136 71 360 1 true p604 [([], 4294967295)] PR604 1150 961 0 U604 140 667 134124 2538) (leftC 71 PR290 1150 1138 U290 1138 [] 2147483647) = true := by decide +kernel
theorem s604 : smallC 136 71 360 1 true p604 [([], 4294967295)] PR604 1150 961 0 U604 140 667 134124 2538 = true := (and_t.mp ee747).1
theorem l290_0 : leftC 71 PR290 1150 1138 U290 1138 [] 2147483647 = true := (and_t.mp ee747).2
theorem ee865 : and (gapC PR140 1066 1063 U140 377 463) (smallC 136 71 360 1 true p509 [([], 4294967295)] PR509 1150 965 0 U509 206 1286 125572 3044) = true := by decide +kernel
theorem g140_377 : gapC PR140 1066 1063 U140 377 463 = true := (and_t.mp ee865).1
theorem s509 : smallC 136 71 360 1 true p509 [([], 4294967295)] PR509 1150 965 0 U509 206 1286 125572 3044 = true := (and_t.mp ee865).2
theorem ee893 : and (rightsC 71 360 PR205 1150 1147 U205 140 1766 1470 [([], 4294967295)]) (rightsC 71 360 PR115 1150 1067 U115 211 2755 4688 [([], 4294967295)]) = true := by decide +kernel
theorem r205_0 : rightsC 71 360 PR205 1150 1147 U205 140 1766 1470 [([], 4294967295)] = true := (and_t.mp ee893).1
theorem r115_0 : rightsC 71 360 PR115 1150 1067 U115 211 2755 4688 [([], 4294967295)] = true := (and_t.mp ee893).2
theorem g364_78 : gapC PR364 1150 1147 U364 78 98 = true := by decide +kernel
end N7

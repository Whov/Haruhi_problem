import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee288 : and (gapC PR136 1150 1108 U136 479 230) (leftC 71 PR262 1150 1007 U262 1007 [] 2147483647) = true := by decide +kernel
theorem g136_479 : gapC PR136 1150 1108 U136 479 230 = true := (and_t.mp ee288).1
theorem l262_0 : leftC 71 PR262 1150 1007 U262 1007 [] 2147483647 = true := (and_t.mp ee288).2
theorem ee592 : and (smallC 136 71 360 1 true p22 [([], 4294967295)] PR22 1150 1126 0 U22 169 981 132469 2058) (leftC 71 PR159 1150 1105 U159 1105 [] 2147483647) = true := by decide +kernel
theorem s22 : smallC 136 71 360 1 true p22 [([], 4294967295)] PR22 1150 1126 0 U22 169 981 132469 2058 = true := (and_t.mp ee592).1
theorem l159_0 : leftC 71 PR159 1150 1105 U159 1105 [] 2147483647 = true := (and_t.mp ee592).2
theorem ee890 : and (rightsC 71 360 PR51 1150 1149 U51 182 2488 3768 [([], 4294967295)]) (rightsC 71 360 PR216 1150 1011 U216 182 2424 3774 [([], 4294967295)]) = true := by decide +kernel
theorem r51_0 : rightsC 71 360 PR51 1150 1149 U51 182 2488 3768 [([], 4294967295)] = true := (and_t.mp ee890).1
theorem r216_0 : rightsC 71 360 PR216 1150 1011 U216 182 2424 3774 [([], 4294967295)] = true := (and_t.mp ee890).2
theorem ee605 : and (gapC PR306 1150 1144 U306 539 301) (leftC 71 PR276 1150 1059 U276 1059 [] 2147483647) = true := by decide +kernel
theorem g306_539 : gapC PR306 1150 1144 U306 539 301 = true := (and_t.mp ee605).1
theorem l276_0 : leftC 71 PR276 1150 1059 U276 1059 [] 2147483647 = true := (and_t.mp ee605).2
theorem g300_492 : gapC PR300 1150 1143 U300 492 347 = true := by decide +kernel
end N7

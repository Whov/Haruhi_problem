import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee840 : and (rightsC 71 360 PR246 982 981 U246 169 3909 3972 [([], 3758096383)]) (rightsC 71 360 PR194 1150 1054 U194 190 1756 391 [([], 4294967295)]) = true := by decide +kernel
theorem r246_0 : rightsC 71 360 PR246 982 981 U246 169 3909 3972 [([], 3758096383)] = true := (and_t.mp ee840).1
theorem r194_0 : rightsC 71 360 PR194 1150 1054 U194 190 1756 391 [([], 4294967295)] = true := (and_t.mp ee840).2
theorem ee732 : and (gapC PR222 1150 1122 U222 486 66) (leftC 71 PR533 1150 1066 U533 1066 [] 2147483647) = true := by decide +kernel
theorem g222_486 : gapC PR222 1150 1122 U222 486 66 = true := (and_t.mp ee732).1
theorem l533_0 : leftC 71 PR533 1150 1066 U533 1066 [] 2147483647 = true := (and_t.mp ee732).2
theorem ee546 : and (gapC PR246 982 981 U246 0 300) (leftC 71 PR323 1150 1052 U323 1046 [] 2147483647) = true := by decide +kernel
theorem g246_0 : gapC PR246 982 981 U246 0 300 = true := (and_t.mp ee546).1
theorem l323_0 : leftC 71 PR323 1150 1052 U323 1046 [] 2147483647 = true := (and_t.mp ee546).2
theorem ee877 : and (rightsC 71 360 PR562 1150 1069 U562 111 1632 1736 [([], 4294967295)]) (gapC PR274 1150 1115 U274 624 216) = true := by decide +kernel
theorem r562_0 : rightsC 71 360 PR562 1150 1069 U562 111 1632 1736 [([], 4294967295)] = true := (and_t.mp ee877).1
theorem g274_624 : gapC PR274 1150 1115 U274 624 216 = true := (and_t.mp ee877).2
theorem g166_446 : gapC PR166 1150 1147 U166 446 285 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee702 : and (gapC PR467 1150 1149 U467 126 68) (leftC 71 PR328 1150 1103 U328 1103 [] 2147483647) = true := by decide +kernel
theorem g467_126 : gapC PR467 1150 1149 U467 126 68 = true := (and_t.mp ee702).1
theorem l328_0 : leftC 71 PR328 1150 1103 U328 1103 [] 2147483647 = true := (and_t.mp ee702).2
theorem ee519 : and (gapC PR217 1150 1149 U217 270 96) (leftC 71 PR278 1150 1116 U278 1116 [] 2147483647) = true := by decide +kernel
theorem g217_270 : gapC PR217 1150 1149 U217 270 96 = true := (and_t.mp ee519).1
theorem l278_0 : leftC 71 PR278 1150 1116 U278 1116 [] 2147483647 = true := (and_t.mp ee519).2
theorem ee824 : and (rightsC 71 360 PR84 1150 1143 U84 182 4916 3770 [([], 4227858431), ([26], 3758096383), ([26, 29], 3758096383)]) (rightsC 71 360 PR534 1150 939 U534 190 2403 1742 [([], 4294967295)]) = true := by decide +kernel
theorem r84_0 : rightsC 71 360 PR84 1150 1143 U84 182 4916 3770 [([], 4227858431), ([26], 3758096383), ([26, 29], 3758096383)] = true := (and_t.mp ee824).1
theorem r534_0 : rightsC 71 360 PR534 1150 939 U534 190 2403 1742 [([], 4294967295)] = true := (and_t.mp ee824).2
theorem ee1015 : and (gapC PR100 1150 1108 U100 425 415) (rightsC 71 360 PR215 1066 1065 U215 324 1335 386 [([27, 27], 4294967295)]) = true := by decide +kernel
theorem g100_425 : gapC PR100 1150 1108 U100 425 415 = true := (and_t.mp ee1015).1
theorem r215_4 : rightsC 71 360 PR215 1066 1065 U215 324 1335 386 [([27, 27], 4294967295)] = true := (and_t.mp ee1015).2
theorem g570_175 : gapC PR570 1150 1149 U570 175 58 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee408 : and (gapC PR363 1150 1149 U363 312 56) (leftC 71 PR128 1066 1015 U128 1015 [] 2147483647) = true := by decide +kernel
theorem g363_312 : gapC PR363 1150 1149 U363 312 56 = true := (and_t.mp ee408).1
theorem l128_0 : leftC 71 PR128 1066 1015 U128 1015 [] 2147483647 = true := (and_t.mp ee408).2
theorem ee842 : and (gapC PR546 1150 1007 U546 0 840) (smallC 136 71 360 1 true p88 [([], 4294967295)] PR88 1000 862 0 U88 119 3434 110809 7054) = true := by decide +kernel
theorem g546_0 : gapC PR546 1150 1007 U546 0 840 = true := (and_t.mp ee842).1
theorem s88 : smallC 136 71 360 1 true p88 [([], 4294967295)] PR88 1000 862 0 U88 119 3434 110809 7054 = true := (and_t.mp ee842).2
theorem ee927 : and (gapC PR466 1150 1020 U466 398 442) (gapC PR349 1150 1075 U349 536 304) = true := by decide +kernel
theorem g466_398 : gapC PR466 1150 1020 U466 398 442 = true := (and_t.mp ee927).1
theorem g349_536 : gapC PR349 1150 1075 U349 536 304 = true := (and_t.mp ee927).2
theorem ee784 : and (gapP PR215 1066 1065 U215 152 4 [29, 29, 29, 27, 29, 29, 29, 27] 2147483647) (rightsC 71 360 PR552 1150 980 U552 190 2109 312 [([], 4294967295)]) = true := by decide +kernel
theorem g215_152_4_8 : gapP PR215 1066 1065 U215 152 4 [29, 29, 29, 27, 29, 29, 29, 27] 2147483647 = true := (and_t.mp ee784).1
theorem r552_0 : rightsC 71 360 PR552 1150 980 U552 190 2109 312 [([], 4294967295)] = true := (and_t.mp ee784).2
theorem g328_346 : gapC PR328 1150 1103 U328 346 166 = true := by decide +kernel
end N7

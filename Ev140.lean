import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee712 : and (rightsC 71 360 PR215 1066 1065 U215 324 1335 386 [([26, 29, 29], 4160749567), ([27, 29, 29], 4160749567)]) (smallC 136 71 360 1 true p530 [([], 4294967295)] PR530 1150 928 0 U530 180 3924 116852 2527) = true := by decide +kernel
theorem r215_3 : rightsC 71 360 PR215 1066 1065 U215 324 1335 386 [([26, 29, 29], 4160749567), ([27, 29, 29], 4160749567)] = true := (and_t.mp ee712).1
theorem s530 : smallC 136 71 360 1 true p530 [([], 4294967295)] PR530 1150 928 0 U530 180 3924 116852 2527 = true := (and_t.mp ee712).2
theorem ee1078 : and (gapC PR588 1150 1010 U588 486 354) (rightsC 71 360 PR8 1066 990 U8 161 1728 156 [([], 4294967295)]) = true := by decide +kernel
theorem g588_486 : gapC PR588 1150 1010 U588 486 354 = true := (and_t.mp ee1078).1
theorem r8_0 : rightsC 71 360 PR8 1066 990 U8 161 1728 156 [([], 4294967295)] = true := (and_t.mp ee1078).2
theorem ee485 : and (gapC PR612 1150 1224 U612 58 7) (leftC 71 PR546 1150 1007 U546 1007 [] 2147483647) = true := by decide +kernel
theorem g612_58 : gapC PR612 1150 1224 U612 58 7 = true := (and_t.mp ee485).1
theorem l546_0 : leftC 71 PR546 1150 1007 U546 1007 [] 2147483647 = true := (and_t.mp ee485).2
theorem ee1022 : and (rightsC 71 360 PR124 1150 1146 U124 232 2068 294 [([27], 4294967295)]) (smallC 136 71 360 1 true p464 [([], 4294967295)] PR464 1150 918 31 U464 106 4437 127237 3663) = true := by decide +kernel
theorem r124_0 : rightsC 71 360 PR124 1150 1146 U124 232 2068 294 [([27], 4294967295)] = true := (and_t.mp ee1022).1
theorem s464 : smallC 136 71 360 1 true p464 [([], 4294967295)] PR464 1150 918 31 U464 106 4437 127237 3663 = true := (and_t.mp ee1022).2
theorem g159_0 : gapC PR159 1150 1105 U159 0 219 = true := by decide +kernel
end N7

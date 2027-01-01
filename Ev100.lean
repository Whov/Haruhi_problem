import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1123 : and (gapC PR576 1150 1008 U576 486 354) (and (rightsC 71 360 PR106 982 898 U106 261 2392 1538 [([], 4294967295)]) (smallC 136 71 360 1 true p571 [([], 4294967295)] PR571 1150 828 0 U571 114 3439 123093 4236)) = true := by decide +kernel
theorem g576_486 : gapC PR576 1150 1008 U576 486 354 = true := (and_t.mp ee1123).1
theorem r106_0 : rightsC 71 360 PR106 982 898 U106 261 2392 1538 [([], 4294967295)] = true := (and_t.mp (and_t.mp ee1123).2).1
theorem s571 : smallC 136 71 360 1 true p571 [([], 4294967295)] PR571 1150 828 0 U571 114 3439 123093 4236 = true := (and_t.mp (and_t.mp ee1123).2).2
theorem ee968 : and (rightsC 71 360 PR28 1150 1149 U28 182 2828 3770 [([27, 29, 29], 3758096383)]) (gapC PR171 1150 1072 U171 530 310) = true := by decide +kernel
theorem r28_1 : rightsC 71 360 PR28 1150 1149 U28 182 2828 3770 [([27, 29, 29], 3758096383)] = true := (and_t.mp ee968).1
theorem g171_530 : gapC PR171 1150 1072 U171 530 310 = true := (and_t.mp ee968).2
theorem ee699 : and (smallC 136 71 360 1 true p232 [([], 4294967295)] PR232 1150 940 0 U232 140 24 134290 2351) (smallC 136 71 360 1 true p281 [([], 4294967295)] PR281 1150 790 0 U281 280 936 114391 2550) = true := by decide +kernel
theorem s232 : smallC 136 71 360 1 true p232 [([], 4294967295)] PR232 1150 940 0 U232 140 24 134290 2351 = true := (and_t.mp ee699).1
theorem s281 : smallC 136 71 360 1 true p281 [([], 4294967295)] PR281 1150 790 0 U281 280 936 114391 2550 = true := (and_t.mp ee699).2
theorem g422_0 : gapC PR422 1150 971 U422 0 778 = true := by decide +kernel
theorem g84_244 : gapC PR84 1150 1143 U84 244 189 = true := by decide +kernel
theorem g363_0 : gapC PR363 1150 1149 U363 0 36 = true := by decide +kernel
end N7

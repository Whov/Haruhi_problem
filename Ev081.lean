import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1140 : and (rightsC 71 360 PR261 1150 1026 U261 119 1450 1116 [([], 4294967295)]) (and (rightsC 71 360 PR339 1150 1031 U339 140 1718 804 [([], 4294967295)]) (and (rightsC 71 360 PR330 1150 1123 U330 111 2507 726 [([], 4294967295)]) (and (smallC 136 71 360 1 true p133 [([], 4294967295)] PR133 1150 834 0 U133 177 4156 127512 3273) (rightsC 71 360 PR485 1066 971 U485 98 1291 1034 [([], 4294967295)])))) = true := by decide +kernel
theorem r261_0 : rightsC 71 360 PR261 1150 1026 U261 119 1450 1116 [([], 4294967295)] = true := (and_t.mp ee1140).1
theorem r339_0 : rightsC 71 360 PR339 1150 1031 U339 140 1718 804 [([], 4294967295)] = true := (and_t.mp (and_t.mp ee1140).2).1
theorem r330_0 : rightsC 71 360 PR330 1150 1123 U330 111 2507 726 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp ee1140).2).2).1
theorem s133 : smallC 136 71 360 1 true p133 [([], 4294967295)] PR133 1150 834 0 U133 177 4156 127512 3273 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1140).2).2).2).1
theorem r485_0 : rightsC 71 360 PR485 1066 971 U485 98 1291 1034 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1140).2).2).2).2
theorem ee715 : and (smallC 136 71 360 1 true p443 [([], 4294967295)] PR443 1150 952 0 U443 169 4154 131661 2692) (gapC PR520 1150 1042 U520 782 58) = true := by decide +kernel
theorem s443 : smallC 136 71 360 1 true p443 [([], 4294967295)] PR443 1150 952 0 U443 169 4154 131661 2692 = true := (and_t.mp ee715).1
theorem g520_782 : gapC PR520 1150 1042 U520 782 58 = true := (and_t.mp ee715).2
theorem ee932 : and (gapC PR215 1066 1065 U215 252 18) (rightsC 71 360 PR153 1150 1057 U153 161 2335 60 [([], 4294967295)]) = true := by decide +kernel
theorem g215_252 : gapC PR215 1066 1065 U215 252 18 = true := (and_t.mp ee932).1
theorem r153_0 : rightsC 71 360 PR153 1150 1057 U153 161 2335 60 [([], 4294967295)] = true := (and_t.mp ee932).2
theorem g69_0 : gapC PR69 1090 986 U69 0 368 = true := by decide +kernel
theorem g609_0 : gapC PR609 1150 1018 U609 0 302 = true := by decide +kernel
end N7

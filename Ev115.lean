import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee37 : and (gapC PR87 1150 1146 U87 421 374) (smallC 136 71 360 1 true p483 [([], 4093640703), ([26], 3758096383), ([26, 29], 3758096383), ([27], 3758096383), ([27, 29], 3758096383)] PR483 172 0 0 U483 182 864 12875 7766) = true := by decide +kernel
theorem g87_421 : gapC PR87 1150 1146 U87 421 374 = true := (and_t.mp ee37).1
theorem s483 : smallC 136 71 360 1 true p483 [([], 4093640703), ([26], 3758096383), ([26, 29], 3758096383), ([27], 3758096383), ([27, 29], 3758096383)] PR483 172 0 0 U483 182 864 12875 7766 = true := (and_t.mp ee37).2
theorem ee544 : and (gapC PR139 1150 965 U139 0 840) (leftC 71 PR484 1150 1011 U484 1011 [] 2147483647) = true := by decide +kernel
theorem g139_0 : gapC PR139 1150 965 U139 0 840 = true := (and_t.mp ee544).1
theorem l484_0 : leftC 71 PR484 1150 1011 U484 1011 [] 2147483647 = true := (and_t.mp ee544).2
theorem ee607 : and (smallC 136 71 360 1 true p492 [([], 4294967295)] PR492 1150 1035 0 U492 169 1712 131823 2613) (leftC 71 PR548 1150 1080 U548 1080 [] 2147483647) = true := by decide +kernel
theorem s492 : smallC 136 71 360 1 true p492 [([], 4294967295)] PR492 1150 1035 0 U492 169 1712 131823 2613 = true := (and_t.mp ee607).1
theorem l548_0 : leftC 71 PR548 1150 1080 U548 1080 [] 2147483647 = true := (and_t.mp ee607).2
theorem ee1114 : and (smallC 136 71 360 1 true p268 [([], 4294967295)] PR268 1150 1000 0 U268 169 397 130614 3787) (gapC PR610 1150 1149 U610 715 125) = true := by decide +kernel
theorem s268 : smallC 136 71 360 1 true p268 [([], 4294967295)] PR268 1150 1000 0 U268 169 397 130614 3787 = true := (and_t.mp ee1114).1
theorem g610_715 : gapC PR610 1150 1149 U610 715 125 = true := (and_t.mp ee1114).2
theorem g152_0 : gapC PR152 1150 1039 U152 0 370 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee707 : and (gapC PR612 1150 1224 U612 266 4) (gapC PR119 1150 1072 U119 715 125) = true := by decide +kernel
theorem g612_266 : gapC PR612 1150 1224 U612 266 4 = true := (and_t.mp ee707).1
theorem g119_715 : gapC PR119 1150 1072 U119 715 125 = true := (and_t.mp ee707).2
theorem ee601 : and (gapC PR610 1150 1149 U610 432 4) (leftC 71 PR34 1150 1147 U34 1147 [] 2147483647) = true := by decide +kernel
theorem g610_432 : gapC PR610 1150 1149 U610 432 4 = true := (and_t.mp ee601).1
theorem l34_0 : leftC 71 PR34 1150 1147 U34 1147 [] 2147483647 = true := (and_t.mp ee601).2
theorem ee988 : and (gapC PR222 1150 1122 U222 670 170) (smallC 136 71 360 1 true p424 [([], 4294967295)] PR424 1150 1060 0 U424 106 3686 128381 2630) = true := by decide +kernel
theorem g222_670 : gapC PR222 1150 1122 U222 670 170 = true := (and_t.mp ee988).1
theorem s424 : smallC 136 71 360 1 true p424 [([], 4294967295)] PR424 1150 1060 0 U424 106 3686 128381 2630 = true := (and_t.mp ee988).2
theorem ee870 : and (gapR PR612 1150 1224 U612 78 61) (smallC 136 71 360 1 true p380 [([], 4294967295)] PR380 1150 880 0 U380 98 4965 130743 3538) = true := by decide +kernel
theorem g612_78 : gapR PR612 1150 1224 U612 78 61 = true := (and_t.mp ee870).1
theorem s380 : smallC 136 71 360 1 true p380 [([], 4294967295)] PR380 1150 880 0 U380 98 4965 130743 3538 = true := (and_t.mp ee870).2
theorem g548_272 : gapC PR548 1150 1080 U548 272 512 = true := by decide +kernel
end N7

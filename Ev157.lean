import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee691 : and (gapC PR612 1150 1224 U612 386 10) (leftC 71 PR53 1150 1143 U53 1143 [] 2147483647) = true := by decide +kernel
theorem g612_386 : gapC PR612 1150 1224 U612 386 10 = true := (and_t.mp ee691).1
theorem l53_0 : leftC 71 PR53 1150 1143 U53 1143 [] 2147483647 = true := (and_t.mp ee691).2
theorem ee863 : and (smallC 136 71 360 1 true p334 [([], 4294967295)] PR334 1150 975 0 U334 211 4828 133883 2793) (rightsC 71 360 PR499 1150 1020 U499 182 2527 4032 [([], 4294967295)]) = true := by decide +kernel
theorem s334 : smallC 136 71 360 1 true p334 [([], 4294967295)] PR334 1150 975 0 U334 211 4828 133883 2793 = true := (and_t.mp ee863).1
theorem r499_0 : rightsC 71 360 PR499 1150 1020 U499 182 2527 4032 [([], 4294967295)] = true := (and_t.mp ee863).2
theorem ee478 : and (gapC PR61 1150 1148 U61 312 96) (leftC 71 PR230 1150 1085 U230 1085 [] 2147483647) = true := by decide +kernel
theorem g61_312 : gapC PR61 1150 1148 U61 312 96 = true := (and_t.mp ee478).1
theorem l230_0 : leftC 71 PR230 1150 1085 U230 1085 [] 2147483647 = true := (and_t.mp ee478).2
theorem ee713 : and (smallC 136 71 360 1 true p5 [([], 4294967295)] PR5 1066 1049 0 U5 256 1694 116050 2260) (leftC 71 PR38 1150 1112 U38 1112 [] 2147483647) = true := by decide +kernel
theorem s5 : smallC 136 71 360 1 true p5 [([], 4294967295)] PR5 1066 1049 0 U5 256 1694 116050 2260 = true := (and_t.mp ee713).1
theorem l38_0 : leftC 71 PR38 1150 1112 U38 1112 [] 2147483647 = true := (and_t.mp ee713).2
theorem g51_0 : gapC PR51 1150 1149 U51 0 396 = true := by decide +kernel
end N7

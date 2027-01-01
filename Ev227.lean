import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee869 : and (rightsC 71 360 PR301 1150 1080 U301 119 1546 1842 [([], 4294967295)]) (rightsC 71 360 PR386 1150 988 U386 140 2019 84 [([], 4294967295)]) = true := by decide +kernel
theorem r301_0 : rightsC 71 360 PR301 1150 1080 U301 119 1546 1842 [([], 4294967295)] = true := (and_t.mp ee869).1
theorem r386_0 : rightsC 71 360 PR386 1150 988 U386 140 2019 84 [([], 4294967295)] = true := (and_t.mp ee869).2
theorem ee815 : and (gapC PR580 1150 1081 U580 0 840) (rightsC 71 360 PR265 1150 1002 U265 161 2698 1614 [([], 4294967295)]) = true := by decide +kernel
theorem g580_0 : gapC PR580 1150 1081 U580 0 840 = true := (and_t.mp ee815).1
theorem r265_0 : rightsC 71 360 PR265 1150 1002 U265 161 2698 1614 [([], 4294967295)] = true := (and_t.mp ee815).2
theorem ee964 : and (smallC 136 71 360 1 true p30 [([], 4294967295)] PR30 1150 994 0 U30 111 3807 135491 3504) (smallC 136 71 360 1 true p437 [([], 4294967295)] PR437 1150 886 0 U437 169 422 130796 3491) = true := by decide +kernel
theorem s30 : smallC 136 71 360 1 true p30 [([], 4294967295)] PR30 1150 994 0 U30 111 3807 135491 3504 = true := (and_t.mp ee964).1
theorem s437 : smallC 136 71 360 1 true p437 [([], 4294967295)] PR437 1150 886 0 U437 169 422 130796 3491 = true := (and_t.mp ee964).2
theorem ee797 : and (gapC PR8 1066 990 U8 396 444) (rightsC 71 360 PR308 1150 1004 U308 119 2706 528 [([], 4294967295)]) = true := by decide +kernel
theorem g8_396 : gapC PR8 1066 990 U8 396 444 = true := (and_t.mp ee797).1
theorem r308_0 : rightsC 71 360 PR308 1150 1004 U308 119 2706 528 [([], 4294967295)] = true := (and_t.mp ee797).2
theorem g551_0 : gapC PR551 1150 1016 U551 0 294 = true := by decide +kernel
end N7

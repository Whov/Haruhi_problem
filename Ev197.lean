import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee931 : and (rightsC 71 360 PR14 1150 1076 U14 111 2072 3924 [([], 4294967295)]) (rightsC 71 360 PR100 1150 1108 U100 182 2714 3048 [([], 4294967295)]) = true := by decide +kernel
theorem r14_0 : rightsC 71 360 PR14 1150 1076 U14 111 2072 3924 [([], 4294967295)] = true := (and_t.mp ee931).1
theorem r100_0 : rightsC 71 360 PR100 1150 1108 U100 182 2714 3048 [([], 4294967295)] = true := (and_t.mp ee931).2
theorem ee785 : and (gapC PR612 1150 1224 U612 144 8) (rightsC 71 360 PR182 1150 1107 U182 119 2676 1116 [([], 4294967295)]) = true := by decide +kernel
theorem g612_144 : gapC PR612 1150 1224 U612 144 8 = true := (and_t.mp ee785).1
theorem r182_0 : rightsC 71 360 PR182 1150 1107 U182 119 2676 1116 [([], 4294967295)] = true := (and_t.mp ee785).2
theorem ee479 : and (gapC PR451 1150 1112 U451 0 414) (leftC 71 PR233 1150 1085 U233 1085 [] 2147483647) = true := by decide +kernel
theorem g451_0 : gapC PR451 1150 1112 U451 0 414 = true := (and_t.mp ee479).1
theorem l233_0 : leftC 71 PR233 1150 1085 U233 1085 [] 2147483647 = true := (and_t.mp ee479).2
theorem ee819 : and (gapC PR363 1150 1149 U363 440 46) (smallC 136 71 360 1 true p350 [([], 3758096383)] PR350 1030 899 0 U350 119 2678 114491 6919) = true := by decide +kernel
theorem g363_440 : gapC PR363 1150 1149 U363 440 46 = true := (and_t.mp ee819).1
theorem s350 : smallC 136 71 360 1 true p350 [([], 3758096383)] PR350 1030 899 0 U350 119 2678 114491 6919 = true := (and_t.mp ee819).2
theorem g366_0 : gapC PR366 1150 1017 U366 0 559 = true := by decide +kernel
end N7

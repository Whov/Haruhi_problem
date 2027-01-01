import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee350 : and (gapC PR549 1150 1037 U549 0 488) (leftC 71 PR67 1150 1100 U67 1100 [] 2147483647) = true := by decide +kernel
theorem g549_0 : gapC PR549 1150 1037 U549 0 488 = true := (and_t.mp ee350).1
theorem l67_0 : leftC 71 PR67 1150 1100 U67 1100 [] 2147483647 = true := (and_t.mp ee350).2
theorem ee969 : and (gapC PR451 1150 1112 U451 414 426) (rightsC 71 360 PR514 1150 1041 U514 111 2315 444 [([], 4294967295)]) = true := by decide +kernel
theorem g451_414 : gapC PR451 1150 1112 U451 414 426 = true := (and_t.mp ee969).1
theorem r514_0 : rightsC 71 360 PR514 1150 1041 U514 111 2315 444 [([], 4294967295)] = true := (and_t.mp ee969).2
theorem ee1097 : and (gapR PR215 1066 1065 U215 152 47) (smallC 136 71 360 1 true p277 [([], 4294967295)] PR277 1150 1029 0 U277 169 894 131309 3121) = true := by decide +kernel
theorem g215_152 : gapR PR215 1066 1065 U215 152 47 = true := (and_t.mp ee1097).1
theorem s277 : smallC 136 71 360 1 true p277 [([], 4294967295)] PR277 1150 1029 0 U277 169 894 131309 3121 = true := (and_t.mp ee1097).2
theorem ee1069 : and (rightsC 71 360 PR293 1090 1085 U293 182 1823 3318 [([29], 4160749567)]) (smallC 136 71 360 1 true p4 [([], 4294967295)] PR4 832 786 0 U4 127 2954 91193 4442) = true := by decide +kernel
theorem r293_1 : rightsC 71 360 PR293 1090 1085 U293 182 1823 3318 [([29], 4160749567)] = true := (and_t.mp ee1069).1
theorem s4 : smallC 136 71 360 1 true p4 [([], 4294967295)] PR4 832 786 0 U4 127 2954 91193 4442 = true := (and_t.mp ee1069).2
theorem g44_302 : gapC PR44 1150 1095 U44 302 232 = true := by decide +kernel
end N7

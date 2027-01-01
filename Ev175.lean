import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee586 : and (gapC PR570 1150 1149 U570 50 28) (leftC 71 PR33 1150 1083 U33 1083 [] 2147483647) = true := by decide +kernel
theorem g570_50 : gapC PR570 1150 1149 U570 50 28 = true := (and_t.mp ee586).1
theorem l33_0 : leftC 71 PR33 1150 1083 U33 1083 [] 2147483647 = true := (and_t.mp ee586).2
theorem ee412 : and (gapC PR159 1150 1105 U159 219 215) (leftC 71 PR317 1150 1026 U317 1014 [] 2147483647) = true := by decide +kernel
theorem g159_219 : gapC PR159 1150 1105 U159 219 215 = true := (and_t.mp ee412).1
theorem l317_0 : leftC 71 PR317 1150 1026 U317 1014 [] 2147483647 = true := (and_t.mp ee412).2
theorem ee545 : and (smallC 136 71 360 1 true p221 [([], 4294967295)] PR221 1150 1012 0 U221 190 1742 132836 2727) (leftC 71 PR241 970 950 U241 950 [] 2147483647) = true := by decide +kernel
theorem s221 : smallC 136 71 360 1 true p221 [([], 4294967295)] PR221 1150 1012 0 U221 190 1742 132836 2727 = true := (and_t.mp ee545).1
theorem l241_0 : leftC 71 PR241 970 950 U241 950 [] 2147483647 = true := (and_t.mp ee545).2
theorem ee1037 : and (gapC PR612 1150 1224 U612 486 2) (smallC 136 71 360 1 true p1 [([], 4294967295)] PR1 1066 971 0 U1 140 3434 122024 4736) = true := by decide +kernel
theorem g612_486 : gapC PR612 1150 1224 U612 486 2 = true := (and_t.mp ee1037).1
theorem s1 : smallC 136 71 360 1 true p1 [([], 4294967295)] PR1 1066 971 0 U1 140 3434 122024 4736 = true := (and_t.mp ee1037).2
theorem g263_0 : gapC PR263 1150 1109 U263 0 686 = true := by decide +kernel
end N7

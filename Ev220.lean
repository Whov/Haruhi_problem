import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee535 : and (gapC PR318 1150 1129 U318 300 134) (leftC 71 PR275 1150 1071 U275 1071 [] 2147483647) = true := by decide +kernel
theorem g318_300 : gapC PR318 1150 1129 U318 300 134 = true := (and_t.mp ee535).1
theorem l275_0 : leftC 71 PR275 1150 1071 U275 1071 [] 2147483647 = true := (and_t.mp ee535).2
theorem ee389 : and (gapC PR78 1150 1147 U78 257 253) (leftC 71 PR534 1150 939 U534 939 [] 2147483647) = true := by decide +kernel
theorem g78_257 : gapC PR78 1150 1147 U78 257 253 = true := (and_t.mp ee389).1
theorem l534_0 : leftC 71 PR534 1150 939 U534 939 [] 2147483647 = true := (and_t.mp ee389).2
theorem ee843 : and (smallC 136 71 360 1 true p161 [([], 4294967295)] PR161 1150 1012 0 U161 48 2666 133124 2439) (smallC 136 71 360 1 true p179 [([], 4294967295)] PR179 1150 816 0 U179 177 2407 126813 3954) = true := by decide +kernel
theorem s161 : smallC 136 71 360 1 true p161 [([], 4294967295)] PR161 1150 1012 0 U161 48 2666 133124 2439 = true := (and_t.mp ee843).1
theorem s179 : smallC 136 71 360 1 true p179 [([], 4294967295)] PR179 1150 816 0 U179 177 2407 126813 3954 = true := (and_t.mp ee843).2
theorem ee1109 : and (rightsC 71 360 PR311 1150 1114 U311 111 2704 3636 [([], 4294967295)]) (gapP PR612 1150 1224 U612 254 0 [] 2147483647) = true := by decide +kernel
theorem r311_0 : rightsC 71 360 PR311 1150 1114 U311 111 2704 3636 [([], 4294967295)] = true := (and_t.mp ee1109).1
theorem g612_254_0_0 : gapP PR612 1150 1224 U612 254 0 [] 2147483647 = true := (and_t.mp ee1109).2
theorem g452_0 : gapC PR452 1150 1149 U452 0 247 = true := by decide +kernel
end N7

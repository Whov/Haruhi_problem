import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee758 : and (smallC 136 71 360 1 true p315 [([], 4294967295)] PR315 1150 995 0 U315 119 2598 132916 2630) (gapC PR607 1150 1108 U607 715 125) = true := by decide +kernel
theorem s315 : smallC 136 71 360 1 true p315 [([], 4294967295)] PR315 1150 995 0 U315 119 2598 132916 2630 = true := (and_t.mp ee758).1
theorem g607_715 : gapC PR607 1150 1108 U607 715 125 = true := (and_t.mp ee758).2
theorem ee312 : and (gapC PR612 1150 1224 U612 444 22) (leftC 71 PR265 1150 1002 U265 1002 [] 2147483647) = true := by decide +kernel
theorem g612_444 : gapC PR612 1150 1224 U612 444 22 = true := (and_t.mp ee312).1
theorem l265_0 : leftC 71 PR265 1150 1002 U265 1002 [] 2147483647 = true := (and_t.mp ee312).2
theorem ee1031 : and (rightsC 71 360 PR33 1150 1083 U33 253 2078 318 [([], 4160749567)]) (smallC 136 71 360 1 true p593 [([], 4294967295)] PR593 1150 979 0 U593 169 981 132163 2217) = true := by decide +kernel
theorem r33_0 : rightsC 71 360 PR33 1150 1083 U33 253 2078 318 [([], 4160749567)] = true := (and_t.mp ee1031).1
theorem s593 : smallC 136 71 360 1 true p593 [([], 4294967295)] PR593 1150 979 0 U593 169 981 132163 2217 = true := (and_t.mp ee1031).2
theorem ee972 : and (rightsC 71 360 PR484 1150 1011 U484 240 1998 3678 [([], 4294967295)]) (rightsC 71 360 PR294 1150 1129 U294 190 5020 560 [([27], 3758096383), ([], 3623878655), ([27, 29], 3758096383)]) = true := by decide +kernel
theorem r484_0 : rightsC 71 360 PR484 1150 1011 U484 240 1998 3678 [([], 4294967295)] = true := (and_t.mp ee972).1
theorem r294_0 : rightsC 71 360 PR294 1150 1129 U294 190 5020 560 [([27], 3758096383), ([], 3623878655), ([27, 29], 3758096383)] = true := (and_t.mp ee972).2
theorem g53_206 : gapC PR53 1150 1143 U53 206 210 = true := by decide +kernel
end N7

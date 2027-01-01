import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1134 : and (rightsC 71 360 PR581 1150 1102 U581 182 2887 302 [([], 4093640703), ([26], 3758096383), ([26, 29], 3758096383)]) (and (smallC 136 71 360 1 true p85 [([], 4294967295)] PR85 1150 991 0 U85 119 3434 129232 6310) (and (smallC 136 71 360 1 true p280 [([], 4294967295)] PR280 1150 952 0 U280 140 1239 129858 6795) (rightsC 71 360 PR348 1150 1073 U348 161 1623 804 [([], 4294967295)]))) = true := by decide +kernel
theorem r581_0 : rightsC 71 360 PR581 1150 1102 U581 182 2887 302 [([], 4093640703), ([26], 3758096383), ([26, 29], 3758096383)] = true := (and_t.mp ee1134).1
theorem s85 : smallC 136 71 360 1 true p85 [([], 4294967295)] PR85 1150 991 0 U85 119 3434 129232 6310 = true := (and_t.mp (and_t.mp ee1134).2).1
theorem s280 : smallC 136 71 360 1 true p280 [([], 4294967295)] PR280 1150 952 0 U280 140 1239 129858 6795 = true := (and_t.mp (and_t.mp (and_t.mp ee1134).2).2).1
theorem r348_0 : rightsC 71 360 PR348 1150 1073 U348 161 1623 804 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp ee1134).2).2).2
theorem ee961 : and (smallC 136 71 360 1 true p414 [([], 4294967295)] PR414 1150 1024 0 U414 227 3806 127373 2452) (smallC 136 71 360 1 true p389 [([], 4294967295)] PR389 1150 890 0 U389 198 3615 130115 1876) = true := by decide +kernel
theorem s414 : smallC 136 71 360 1 true p414 [([], 4294967295)] PR414 1150 1024 0 U414 227 3806 127373 2452 = true := (and_t.mp ee961).1
theorem s389 : smallC 136 71 360 1 true p389 [([], 4294967295)] PR389 1150 890 0 U389 198 3615 130115 1876 = true := (and_t.mp ee961).2
theorem ee1061 : and (rightsC 71 360 PR469 1150 1038 U469 161 1531 4759 [([], 4294967295)]) (smallC 136 71 360 1 true p574 [([], 4294967295)] PR574 1150 907 0 U574 119 1622 133133 2325) = true := by decide +kernel
theorem r469_0 : rightsC 71 360 PR469 1150 1038 U469 161 1531 4759 [([], 4294967295)] = true := (and_t.mp ee1061).1
theorem s574 : smallC 136 71 360 1 true p574 [([], 4294967295)] PR574 1150 907 0 U574 119 1622 133133 2325 = true := (and_t.mp ee1061).2
theorem g500_0 : gapC PR500 1150 1002 U500 0 545 = true := by decide +kernel
theorem g332_368 : gapC PR332 1150 1099 U332 368 175 = true := by decide +kernel
end N7

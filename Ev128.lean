import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee204 : and (gapC PR205 1150 1147 U205 251 219) (leftC 71 PR154 1150 976 U154 916 [] 2147483647) = true := by decide +kernel
theorem g205_251 : gapC PR205 1150 1147 U205 251 219 = true := (and_t.mp ee204).1
theorem l154_0 : leftC 71 PR154 1150 976 U154 916 [] 2147483647 = true := (and_t.mp ee204).2
theorem ee477 : and (gapC PR293 1090 1085 U293 384 110) (leftC 71 PR273 1150 1059 U273 1059 [] 2147483647) = true := by decide +kernel
theorem g293_384 : gapC PR293 1090 1085 U293 384 110 = true := (and_t.mp ee477).1
theorem l273_0 : leftC 71 PR273 1150 1059 U273 1059 [] 2147483647 = true := (and_t.mp ee477).2
theorem ee734 : and (smallC 136 71 360 1 true p169 [([], 4294967295)] PR169 1150 1055 0 U169 119 1122 134070 1536) (rightsC 71 360 PR287 1150 1139 U287 111 2738 4792 [([], 4294967295)]) = true := by decide +kernel
theorem s169 : smallC 136 71 360 1 true p169 [([], 4294967295)] PR169 1150 1055 0 U169 119 1122 134070 1536 = true := (and_t.mp ee734).1
theorem r287_0 : rightsC 71 360 PR287 1150 1139 U287 111 2738 4792 [([], 4294967295)] = true := (and_t.mp ee734).2
theorem ee974 : and (gapC PR198 1150 1078 U198 416 424) (smallC 136 71 360 1 true p527 [([], 3758096383)] PR527 1150 887 0 U527 211 4687 131462 5126) = true := by decide +kernel
theorem g198_416 : gapC PR198 1150 1078 U198 416 424 = true := (and_t.mp ee974).1
theorem s527 : smallC 136 71 360 1 true p527 [([], 3758096383)] PR527 1150 887 0 U527 211 4687 131462 5126 = true := (and_t.mp ee974).2
theorem g147_0 : gapC PR147 1150 1042 U147 0 495 = true := by decide +kernel
end N7

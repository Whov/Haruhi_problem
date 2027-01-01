import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee891 : and (smallC 136 71 360 1 true p189 [([], 4294967295)] PR189 982 835 0 U189 77 3222 111395 2371) (rightsC 71 360 PR442 1150 1103 U442 119 1672 1830 [([], 4294967295)]) = true := by decide +kernel
theorem s189 : smallC 136 71 360 1 true p189 [([], 4294967295)] PR189 982 835 0 U189 77 3222 111395 2371 = true := (and_t.mp ee891).1
theorem r442_0 : rightsC 71 360 PR442 1150 1103 U442 119 1672 1830 [([], 4294967295)] = true := (and_t.mp ee891).2
theorem ee670 : and (gapC PR325 1150 1096 U325 451 389) (gapC PR164 1150 1097 U164 752 88) = true := by decide +kernel
theorem g325_451 : gapC PR325 1150 1096 U325 451 389 = true := (and_t.mp ee670).1
theorem g164_752 : gapC PR164 1150 1097 U164 752 88 = true := (and_t.mp ee670).2
theorem ee1086 : and (rightsC 71 360 PR417 1150 1095 U417 140 1911 494 [([], 4294967295)]) (smallC 136 71 360 1 true p279 [([], 4294967295)] PR279 1150 1019 0 U279 169 894 131307 3113) = true := by decide +kernel
theorem r417_0 : rightsC 71 360 PR417 1150 1095 U417 140 1911 494 [([], 4294967295)] = true := (and_t.mp ee1086).1
theorem s279 : smallC 136 71 360 1 true p279 [([], 4294967295)] PR279 1150 1019 0 U279 169 894 131307 3113 = true := (and_t.mp ee1086).2
theorem ee956 : and (smallC 136 71 360 1 true p108 [([], 4294967295)] PR108 1150 1004 0 U108 140 4874 133964 2741) (rightsC 71 360 PR457 1150 1068 U457 111 2712 3636 [([], 4294967295)]) = true := by decide +kernel
theorem s108 : smallC 136 71 360 1 true p108 [([], 4294967295)] PR108 1150 1004 0 U108 140 4874 133964 2741 = true := (and_t.mp ee956).1
theorem r457_0 : rightsC 71 360 PR457 1150 1068 U457 111 2712 3636 [([], 4294967295)] = true := (and_t.mp ee956).2
theorem g318_134 : gapC PR318 1150 1129 U318 134 166 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1126 : and (smallC 136 71 360 1 true p155 [([], 4294967295)] PR155 1150 874 0 U155 227 926 127162 2513) (and (rightsC 71 360 PR201 1150 1040 U201 119 1801 4022 [([], 4294967295)]) (gapC PR393 1150 1090 U393 614 226)) = true := by decide +kernel
theorem s155 : smallC 136 71 360 1 true p155 [([], 4294967295)] PR155 1150 874 0 U155 227 926 127162 2513 = true := (and_t.mp ee1126).1
theorem r201_0 : rightsC 71 360 PR201 1150 1040 U201 119 1801 4022 [([], 4294967295)] = true := (and_t.mp (and_t.mp ee1126).2).1
theorem g393_614 : gapC PR393 1150 1090 U393 614 226 = true := (and_t.mp (and_t.mp ee1126).2).2
theorem ee669 : and (gapC PR373 1150 1149 U373 0 80) (gapC PR263 1150 1109 U263 686 154) = true := by decide +kernel
theorem g373_0 : gapC PR373 1150 1149 U373 0 80 = true := (and_t.mp ee669).1
theorem g263_686 : gapC PR263 1150 1109 U263 686 154 = true := (and_t.mp ee669).2
theorem ee761 : and (gapC PR435 1150 1083 U435 410 430) (rightsC 71 360 PR524 1150 1100 U524 111 2387 3206 [([], 4294967295)]) = true := by decide +kernel
theorem g435_410 : gapC PR435 1150 1083 U435 410 430 = true := (and_t.mp ee761).1
theorem r524_0 : rightsC 71 360 PR524 1150 1100 U524 111 2387 3206 [([], 4294967295)] = true := (and_t.mp ee761).2
theorem g469_300 : gapC PR469 1150 1038 U469 300 317 = true := by decide +kernel
theorem g465_0 : gapC PR465 1150 1043 U465 0 314 = true := by decide +kernel
theorem r548_0 : rightsC 71 360 PR548 1150 1080 U548 161 2277 3972 [([], 4294967295)] = true := by decide +kernel
end N7

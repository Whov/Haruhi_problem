import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee239 : and (gapC PR393 1150 1090 U393 194 209) (leftC 71 PR47 1150 957 U47 957 [] 2147483647) = true := by decide +kernel
theorem g393_194 : gapC PR393 1150 1090 U393 194 209 = true := (and_t.mp ee239).1
theorem l47_0 : leftC 71 PR47 1150 957 U47 957 [] 2147483647 = true := (and_t.mp ee239).2
theorem ee437 : and (gapC PR612 1150 1224 U612 488 7) (rightsC 71 360 PR176 1150 1074 U176 177 2318 3728 [([], 4294967295)]) = true := by decide +kernel
theorem g612_488 : gapC PR612 1150 1224 U612 488 7 = true := (and_t.mp ee437).1
theorem r176_0 : rightsC 71 360 PR176 1150 1074 U176 177 2318 3728 [([], 4294967295)] = true := (and_t.mp ee437).2
theorem ee1083 : and (gapC PR481 1150 1073 U481 429 411) (rightsC 71 360 PR494 1150 1075 U494 111 1825 444 [([], 4294967295)]) = true := by decide +kernel
theorem g481_429 : gapC PR481 1150 1073 U481 429 411 = true := (and_t.mp ee1083).1
theorem r494_0 : rightsC 71 360 PR494 1150 1075 U494 111 1825 444 [([], 4294967295)] = true := (and_t.mp ee1083).2
theorem ee1056 : and (gapC PR522 1150 1040 U522 486 354) (gapC PR370 1150 1127 U370 534 306) = true := by decide +kernel
theorem g522_486 : gapC PR522 1150 1040 U522 486 354 = true := (and_t.mp ee1056).1
theorem g370_534 : gapC PR370 1150 1127 U370 534 306 = true := (and_t.mp ee1056).2
theorem g278_0 : gapC PR278 1150 1116 U278 0 564 = true := by decide +kernel
end N7

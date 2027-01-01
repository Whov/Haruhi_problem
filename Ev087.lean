import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1133 : and (leftC 71 PR313 1150 1149 U313 1117 [] 2147483647) (and (rightsC 71 360 PR119 1150 1072 U119 119 2270 1470 [([], 4294967295)]) (and (smallC 136 71 360 1 true p191 [([], 4294967295)] PR191 1150 922 0 U191 177 2772 127045 3828) (rightsC 71 360 PR45 1150 1028 U45 140 2237 1848 [([], 4294967295)]))) = true := by decide +kernel
theorem l313_0 : leftC 71 PR313 1150 1149 U313 1117 [] 2147483647 = true := (and_t.mp ee1133).1
theorem r119_0 : rightsC 71 360 PR119 1150 1072 U119 119 2270 1470 [([], 4294967295)] = true := (and_t.mp (and_t.mp ee1133).2).1
theorem s191 : smallC 136 71 360 1 true p191 [([], 4294967295)] PR191 1150 922 0 U191 177 2772 127045 3828 = true := (and_t.mp (and_t.mp (and_t.mp ee1133).2).2).1
theorem r45_0 : rightsC 71 360 PR45 1150 1028 U45 140 2237 1848 [([], 4294967295)] = true := (and_t.mp (and_t.mp (and_t.mp ee1133).2).2).2
theorem ee624 : and (rightsC 71 360 PR125 1150 1084 U125 190 1850 1016 [([], 4294967295)]) (smallC 136 71 360 1 true p461 [([], 4294967295)] PR461 982 660 0 U461 133 854 89555 3414) = true := by decide +kernel
theorem r125_0 : rightsC 71 360 PR125 1150 1084 U125 190 1850 1016 [([], 4294967295)] = true := (and_t.mp ee624).1
theorem s461 : smallC 136 71 360 1 true p461 [([], 4294967295)] PR461 982 660 0 U461 133 854 89555 3414 = true := (and_t.mp ee624).2
theorem ee709 : and (gapC PR533 1150 1066 U533 560 280) (smallC 136 71 360 1 true p542 [([], 4294967295)] PR542 1150 654 0 U542 75 4820 110760 2595) = true := by decide +kernel
theorem g533_560 : gapC PR533 1150 1066 U533 560 280 = true := (and_t.mp ee709).1
theorem s542 : smallC 136 71 360 1 true p542 [([], 4294967295)] PR542 1150 654 0 U542 75 4820 110760 2595 = true := (and_t.mp ee709).2
theorem g119_0 : gapC PR119 1150 1072 U119 0 715 = true := by decide +kernel
theorem g256_0 : gapC PR256 1150 1085 U256 0 318 = true := by decide +kernel
end N7

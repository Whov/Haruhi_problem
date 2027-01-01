import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee190 : and (gapC PR14 1150 1076 U14 368 276) (gapC PR594 1150 1042 U594 838 2) = true := by decide +kernel
theorem g14_368 : gapC PR14 1150 1076 U14 368 276 = true := (and_t.mp ee190).1
theorem g594_838 : gapC PR594 1150 1042 U594 838 2 = true := (and_t.mp ee190).2
theorem ee1092 : and (gapC PR610 1150 1149 U610 144 8) (gapC PR373 1150 1149 U373 674 166) = true := by decide +kernel
theorem g610_144 : gapC PR610 1150 1149 U610 144 8 = true := (and_t.mp ee1092).1
theorem g373_674 : gapC PR373 1150 1149 U373 674 166 = true := (and_t.mp ee1092).2
theorem ee753 : and (rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([26, 29, 29, 27, 29, 29, 29], 4294967295), ([25], 3758096383)]) (gapC PR160 1150 1069 U160 726 114) = true := by decide +kernel
theorem r135_3 : rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([26, 29, 29, 27, 29, 29, 29], 4294967295), ([25], 3758096383)] = true := (and_t.mp ee753).1
theorem g160_726 : gapC PR160 1150 1069 U160 726 114 = true := (and_t.mp ee753).2
theorem ee997 : and (gapC PR204 1150 983 U204 459 381) (smallC 136 71 360 1 true p267 [([], 4294967295)] PR267 1150 926 0 U267 169 397 130433 3894) = true := by decide +kernel
theorem g204_459 : gapC PR204 1150 983 U204 459 381 = true := (and_t.mp ee997).1
theorem s267 : smallC 136 71 360 1 true p267 [([], 4294967295)] PR267 1150 926 0 U267 169 397 130433 3894 = true := (and_t.mp ee997).2
theorem g257_0 : gapC PR257 1150 1070 U257 0 674 = true := by decide +kernel
end N7

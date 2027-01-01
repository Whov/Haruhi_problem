import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee56 : and (gapC PR314 1150 1068 U314 0 537) (and (headC 136 71 1 true p609 PR609 1150 1018 0 U609 211 914 134907 1812) (and (headC 136 71 1 true p610 PR610 1150 1149 0 U610 324 1922 137767 1383) (and (headC 136 71 1 true p611 PR611 1150 1149 0 U611 182 3974 138101 1049) (and (stopC 136 71 p612 PR612 1150 1224 1145 U612 366 3366 139157) (leftC 71 PR612 1150 1224 U612 (1224+1145) [] 1073741823))))) = true := by decide +kernel
theorem g314_0 : gapC PR314 1150 1068 U314 0 537 = true := (and_t.mp ee56).1
theorem h609 : headC 136 71 1 true p609 PR609 1150 1018 0 U609 211 914 134907 1812 = true := (and_t.mp (and_t.mp ee56).2).1
theorem h610 : headC 136 71 1 true p610 PR610 1150 1149 0 U610 324 1922 137767 1383 = true := (and_t.mp (and_t.mp (and_t.mp ee56).2).2).1
theorem h611 : headC 136 71 1 true p611 PR611 1150 1149 0 U611 182 3974 138101 1049 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee56).2).2).2).1
theorem h612 : stopC 136 71 p612 PR612 1150 1224 1145 U612 366 3366 139157 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee56).2).2).2).2).1
theorem l612 : leftC 71 PR612 1150 1224 U612 (1224+1145) [] 1073741823 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee56).2).2).2).2).2
theorem ee941 : and (gapC PR572 1150 1145 U572 374 466) (rightsC 71 360 PR123 1150 1008 U123 119 2085 1470 [([], 4294967295)]) = true := by decide +kernel
theorem g572_374 : gapC PR572 1150 1145 U572 374 466 = true := (and_t.mp ee941).1
theorem r123_0 : rightsC 71 360 PR123 1150 1008 U123 119 2085 1470 [([], 4294967295)] = true := (and_t.mp ee941).2
theorem ee982 : and (rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([26], 3758096351)]) (gapR PR610 1150 1149 U610 486 47) = true := by decide +kernel
theorem r135_8 : rightsC 71 360 PR135 1150 1149 U135 253 2003 296 [([26], 3758096351)] = true := (and_t.mp ee982).1
theorem g610_486 : gapR PR610 1150 1149 U610 486 47 = true := (and_t.mp ee982).2
theorem g33_0 : gapC PR33 1150 1083 U33 0 254 = true := by decide +kernel
theorem g415_425 : gapC PR415 1150 1149 U415 425 81 = true := by decide +kernel
end N7

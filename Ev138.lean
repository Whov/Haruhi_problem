import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee538 : and (gapC PR612 1150 1224 U612 312 6) (leftC 71 PR139 1150 965 U139 965 [] 2147483647) = true := by decide +kernel
theorem g612_312 : gapC PR612 1150 1224 U612 312 6 = true := (and_t.mp ee538).1
theorem l139_0 : leftC 71 PR139 1150 965 U139 965 [] 2147483647 = true := (and_t.mp ee538).2
theorem ee739 : and (gapC PR544 1150 1009 U544 0 840) (gapC PR595 1150 981 U595 677 163) = true := by decide +kernel
theorem g544_0 : gapC PR544 1150 1009 U544 0 840 = true := (and_t.mp ee739).1
theorem g595_677 : gapC PR595 1150 981 U595 677 163 = true := (and_t.mp ee739).2
theorem ee339 : and (gapC PR364 1150 1147 U364 291 101) (leftC 71 PR247 1150 1001 U247 1001 [] 2147483647) = true := by decide +kernel
theorem g364_291 : gapC PR364 1150 1147 U364 291 101 = true := (and_t.mp ee339).1
theorem l247_0 : leftC 71 PR247 1150 1001 U247 1001 [] 2147483647 = true := (and_t.mp ee339).2
theorem ee1025 : and (rightsC 71 360 PR551 1150 1016 U551 182 2791 3182 [([], 4160749567), ([27], 3758096383), ([27, 29], 3758096383)]) (rightsC 71 360 PR282 1150 1115 U282 111 2198 4548 [([], 4294967295)]) = true := by decide +kernel
theorem r551_0 : rightsC 71 360 PR551 1150 1016 U551 182 2791 3182 [([], 4160749567), ([27], 3758096383), ([27, 29], 3758096383)] = true := (and_t.mp ee1025).1
theorem r282_0 : rightsC 71 360 PR282 1150 1115 U282 111 2198 4548 [([], 4294967295)] = true := (and_t.mp ee1025).2
theorem g570_233 : gapC PR570 1150 1149 U570 233 67 = true := by decide +kernel
end N7

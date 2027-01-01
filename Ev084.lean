import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee17 : and (gapC PR516 1150 982 U516 0 433) (and (leftC 71 PR579 1150 1070 U579 1070 [] 2147483647) (and (leftC 71 PR580 1150 1081 U580 1081 [] 2147483647) (leftC 71 PR75 1150 1149 U75 1149 [] 2147483647))) = true := by decide +kernel
theorem g516_0 : gapC PR516 1150 982 U516 0 433 = true := (and_t.mp ee17).1
theorem l579_0 : leftC 71 PR579 1150 1070 U579 1070 [] 2147483647 = true := (and_t.mp (and_t.mp ee17).2).1
theorem l580_0 : leftC 71 PR580 1150 1081 U580 1081 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp ee17).2).2).1
theorem l75_0 : leftC 71 PR75 1150 1149 U75 1149 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp ee17).2).2).2
theorem ee453 : and (gapC PR250 1150 1094 U250 0 302) (gapC PR24 1150 1042 U24 815 25) = true := by decide +kernel
theorem g250_0 : gapC PR250 1150 1094 U250 0 302 = true := (and_t.mp ee453).1
theorem g24_815 : gapC PR24 1150 1042 U24 815 25 = true := (and_t.mp ee453).2
theorem ee486 : and (gapC PR124 1150 1146 U124 296 112) (leftC 71 PR153 1150 1057 U153 1057 [] 2147483647) = true := by decide +kernel
theorem g124_296 : gapC PR124 1150 1146 U124 296 112 = true := (and_t.mp ee486).1
theorem l153_0 : leftC 71 PR153 1150 1057 U153 1057 [] 2147483647 = true := (and_t.mp ee486).2
theorem g415_248 : gapC PR415 1150 1149 U415 248 113 = true := by decide +kernel
theorem g363_528 : gapC PR363 1150 1149 U363 528 30 = true := by decide +kernel
end N7

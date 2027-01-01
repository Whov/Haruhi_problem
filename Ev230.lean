import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee212 : and (gapC PR159 1150 1105 U159 434 394) (leftC 71 PR348 1150 1073 U348 1073 [] 2147483647) = true := by decide +kernel
theorem g159_434 : gapC PR159 1150 1105 U159 434 394 = true := (and_t.mp ee212).1
theorem l348_0 : leftC 71 PR348 1150 1073 U348 1073 [] 2147483647 = true := (and_t.mp ee212).2
theorem ee571 : and (gapC PR270 1150 1059 U270 0 840) (gapC PR552 1150 980 U552 809 31) = true := by decide +kernel
theorem g270_0 : gapC PR270 1150 1059 U270 0 840 = true := (and_t.mp ee571).1
theorem g552_809 : gapC PR552 1150 980 U552 809 31 = true := (and_t.mp ee571).2
theorem ee749 : and (gapC PR611 1150 1149 U611 504 32) (rightsC 71 360 PR48 1150 962 U48 140 2319 24 [([], 4294967295)]) = true := by decide +kernel
theorem g611_504 : gapC PR611 1150 1149 U611 504 32 = true := (and_t.mp ee749).1
theorem r48_0 : rightsC 71 360 PR48 1150 962 U48 140 2319 24 [([], 4294967295)] = true := (and_t.mp ee749).2
theorem ee598 : and (gapC PR496 982 981 U496 0 560) (leftC 71 PR231 1150 1148 U231 1148 [] 2147483647) = true := by decide +kernel
theorem g496_0 : gapC PR496 982 981 U496 0 560 = true := (and_t.mp ee598).1
theorem l231_0 : leftC 71 PR231 1150 1148 U231 1148 [] 2147483647 = true := (and_t.mp ee598).2
theorem g217_554 : gapC PR217 1150 1149 U217 554 218 = true := by decide +kernel
end N7

import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee280 : and (gapC PR348 1150 1073 U348 0 420) (leftC 71 PR586 1150 1040 U586 1040 [] 2147483647) = true := by decide +kernel
theorem g348_0 : gapC PR348 1150 1073 U348 0 420 = true := (and_t.mp ee280).1
theorem l586_0 : leftC 71 PR586 1150 1040 U586 1040 [] 2147483647 = true := (and_t.mp ee280).2
theorem ee593 : and (gapC PR61 1150 1148 U61 152 46) (leftC 71 PR516 1150 982 U516 982 [] 2147483647) = true := by decide +kernel
theorem g61_152 : gapC PR61 1150 1148 U61 152 46 = true := (and_t.mp ee593).1
theorem l516_0 : leftC 71 PR516 1150 982 U516 982 [] 2147483647 = true := (and_t.mp ee593).2
theorem ee764 : and (gapC PR611 1150 1149 U611 54 24) (gapC PR519 1150 1075 U519 681 159) = true := by decide +kernel
theorem g611_54 : gapC PR611 1150 1149 U611 54 24 = true := (and_t.mp ee764).1
theorem g519_681 : gapC PR519 1150 1075 U519 681 159 = true := (and_t.mp ee764).2
theorem ee506 : and (gapC PR211 1090 1082 U211 540 300) (leftC 71 PR500 1150 1002 U500 1002 [] 2147483647) = true := by decide +kernel
theorem g211_540 : gapC PR211 1090 1082 U211 540 300 = true := (and_t.mp ee506).1
theorem l500_0 : leftC 71 PR500 1150 1002 U500 1002 [] 2147483647 = true := (and_t.mp ee506).2
theorem g160_0 : gapC PR160 1150 1069 U160 0 318 = true := by decide +kernel
end N7

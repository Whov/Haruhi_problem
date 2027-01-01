import Cases.N1_26
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_26_176 : gapC PR1_26 3650 2983 U1_26 176 166 = true := by decide +kernel
theorem h1_26 : headC INV 769 451 1 true p1_26 PR1_26 3650 2983 0 U1_26 639 4432 2670250 33734 = true := by decide +kernel
end K8

import Cases.N1_7
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_7_1786 : gapC PR1_7 3650 2779 U1_7 1786 767 = true := by decide +kernel
theorem h1_7 : headC INV 769 451 1 true p1_7 PR1_7 3650 2779 0 U1_7 188 54 2670800 32980 = true := by decide +kernel
end K8

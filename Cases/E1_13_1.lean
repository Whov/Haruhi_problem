import Cases.N1_13
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_13_901 : gapC PR1_13 3945 3287 U1_13 901 1323 = true := by decide +kernel
theorem h1_13 : headC INV 769 451 1 true p1_13 PR1_13 3945 3287 0 U1_13 188 1967 2840760 81828 = true := by decide +kernel
end K8

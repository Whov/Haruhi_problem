import Cases.N1_22
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_22_4389 : gapC PR1_22 3650 2937 U1_22 4389 963 = true := by decide +kernel
theorem h1_22 : headC INV 769 451 1 true p1_22 PR1_22 3650 2937 0 U1_22 188 4060 2670800 33138 = true := by decide +kernel
end K8

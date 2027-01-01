import Cases.N1_11
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_11_4125 : gapC PR1_11 3945 2996 U1_11 4125 1525 = true := by decide +kernel
theorem h1_11 : headC INV 769 451 1 true p1_11 PR1_11 3945 2996 0 U1_11 188 4215 2840760 81537 = true := by decide +kernel
end K8

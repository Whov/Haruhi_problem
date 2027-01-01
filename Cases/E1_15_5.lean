import Cases.N1_15
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_15_3748 : gapC PR1_15 3440 2569 U1_15 3748 669 = true := by decide +kernel
theorem h1_15 : headC INV 769 451 1 true p1_15 PR1_15 3440 2569 0 U1_15 188 1111 2525120 23050 = true := by decide +kernel
end K8

import Cases.N1_23
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_23_0 : gapC PR1_23 4000 3042 U1_23 0 250 = true := by decide +kernel
theorem h1_23 : headC INV 769 451 1 true p1_23 PR1_23 4000 3042 0 U1_23 639 756 2913000 50043 = true := by decide +kernel
end K8

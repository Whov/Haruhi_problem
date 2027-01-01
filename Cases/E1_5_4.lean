import Cases.N1_5
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_5_4816 : gapC PR1_5 3300 2593 U1_5 4816 732 = true := by decide +kernel
theorem h1_5 : headC INV 769 451 1 true p1_5 PR1_5 3300 2593 0 U1_5 1090 422 2427000 17594 = true := by decide +kernel
end K8

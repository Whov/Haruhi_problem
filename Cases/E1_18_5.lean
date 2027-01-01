import Cases.N1_18
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_18_623 : gapC PR1_18 3440 2755 U1_18 623 80 = true := by decide +kernel
theorem h1_18 : headC INV 769 451 1 true p1_18 PR1_18 3440 2755 0 U1_18 1090 1436 2524080 24276 = true := by decide +kernel
end K8

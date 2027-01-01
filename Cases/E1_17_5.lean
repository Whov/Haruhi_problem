import Cases.N1_17
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_17_3189 : gapC PR1_17 3440 2794 U1_17 3189 736 = true := by decide +kernel
theorem h1_17 : headC INV 769 451 1 true p1_17 PR1_17 3440 2794 0 U1_17 188 1441 2525120 23275 = true := by decide +kernel
end K8

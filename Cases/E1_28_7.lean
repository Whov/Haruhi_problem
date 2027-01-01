import Cases.N1_28
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_28_1260 : gapC PR1_28 3195 2484 U1_28 1260 407 = true := by decide +kernel
theorem h1_28 : headC INV 769 451 1 true p1_28 PR1_28 3195 2484 0 U1_28 1090 1738 2354190 12595 = true := by decide +kernel
end K8

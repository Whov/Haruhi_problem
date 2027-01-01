import Cases.N1_24
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_24_125 : gapC PR1_24 3440 2573 U1_24 125 120 = true := by decide +kernel
theorem h1_24 : headC INV 769 451 1 true p1_24 PR1_24 3440 2573 0 U1_24 188 2540 2525120 23054 = true := by decide +kernel
end K8

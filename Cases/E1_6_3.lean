import Cases.N1_6
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_6_685 : gapC PR1_6 4000 3419 U1_6 685 922 = true := by decide +kernel
theorem h1_6 : headC INV 769 451 1 true p1_6 PR1_6 4000 3419 181 U1_6 188 2563 2913600 50001 = true := by decide +kernel
end K8

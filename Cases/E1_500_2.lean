import Cases.N1_500
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_500_479 : gapC PR1_500 3945 2862 U1_500 479 1176 = true := by decide +kernel
theorem h1_500 : headC INV 769 451 1 true p1_500 PR1_500 3945 2862 1501 U1_500 86 4892 2825550 82334 = true := by decide +kernel
end K8

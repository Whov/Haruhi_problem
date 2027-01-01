import Cases.N1_400
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_400_1650 : gapC PR1_400 3230 2496 U1_400 1650 890 = true := by decide +kernel
theorem h1_400 : headC INV 769 451 1 true p1_400 PR1_400 3230 2496 1381 U1_400 86 2198 2366700 14458 = true := by decide +kernel
end K8

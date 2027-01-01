import Cases.N1_16
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_16_1456 : gapC PR1_16 4000 2979 U1_16 1456 1069 = true := by decide +kernel
theorem h1_16 : headC INV 769 451 1 true p1_16 PR1_16 4000 2979 0 U1_16 188 4451 2913600 49380 = true := by decide +kernel
end K8

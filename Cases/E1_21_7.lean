import Cases.N1_21
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_21_1711 : gapC PR1_21 3195 2824 U1_21 1711 462 = true := by decide +kernel
theorem h1_21 : headC INV 769 451 1 true p1_21 PR1_21 3195 2824 0 U1_21 1090 694 2354190 12935 = true := by decide +kernel
end K8

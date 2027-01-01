import Cases.N1_8
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_8_3638 : gapC PR1_8 3650 2726 U1_8 3638 1219 = true := by decide +kernel
theorem h1_8 : headC INV 769 451 1 true p1_8 PR1_8 3650 2726 121 U1_8 1090 301 2669700 34148 = true := by decide +kernel
end K8

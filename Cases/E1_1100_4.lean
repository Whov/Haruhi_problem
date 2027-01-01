import Cases.N1_1100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_1100_862 : gapC PR1_1100 3160 2534 U1_1100 862 741 = true := by decide +kernel
theorem h1_1100 : headC INV 769 451 1 true p1_1100 PR1_1100 3160 2534 0 U1_1100 988 4528 2317440 10855 = true := by decide +kernel
end K8

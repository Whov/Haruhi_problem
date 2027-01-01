import Cases.N1_11020100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_11020100_1098 : gapC PR1_11020100 3160 2340 U1_11020100 1098 1110 = true := by decide +kernel
theorem h1_11020100 : headC INV 769 451 1 true p1_11020100 PR1_11020100 3160 2340 0 U1_11020100 784 1925 2292480 10341 = true := by decide +kernel
end K8

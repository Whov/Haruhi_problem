import Cases.N1_9
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_9_79 : gapC PR1_9 3125 2351 U1_9 79 98 = true := by decide +kernel
theorem h1_9 : headC INV 769 451 1 true p1_9 PR1_9 3125 2351 0 U1_9 188 873 2306600 8252 = true := by decide +kernel
end K8

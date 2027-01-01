import Cases.N1_20
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_20_501 : gapC PR1_20 3945 3176 U1_20 501 1197 = true := by decide +kernel
theorem h1_20 : headC INV 769 451 1 true p1_20 PR1_20 3945 3176 0 U1_20 188 699 2816480 105997 = true := by decide +kernel
end K8

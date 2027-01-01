import Cases.N1_5040102010101
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_5040102010101_1244 : gapC PR1_5040102010101 3300 2347 U1_5040102010101 1244 1781 = true := by decide +kernel
theorem h1_5040102010101 : headC INV 769 451 1 true p1_5040102010101 PR1_5040102010101 3300 2347 1381 U1_5040102010101 478 3689 2349000 17529 = true := by decide +kernel
end K8

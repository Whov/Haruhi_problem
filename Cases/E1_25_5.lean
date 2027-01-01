import Cases.N1_25
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_25_4608 : gapC PR1_25 3300 2584 U1_25 4608 415 = true := by decide +kernel
theorem h1_25 : headC INV 769 451 1 true p1_25 PR1_25 3300 2584 0 U1_25 1090 2535 2427000 17585 = true := by decide +kernel
end K8

import Cases.N1_12
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_12_485 : gapC PR1_12 3307 2583 U1_12 485 119 = true := by decide +kernel
theorem h1_12 : headC INV 769 451 1 true p1_12 PR1_12 3307 2583 0 U1_12 1090 1024 2431854 17910 = true := by decide +kernel
end K8

import Cases.N1_25
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_25_1378 : gapC PR1_25 3300 2584 U1_25 1378 512 = true := by decide +kernel
theorem g1_25_606 : gapC PR1_25 3300 2584 U1_25 606 54 = true := by decide +kernel
end K8

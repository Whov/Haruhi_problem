import Cases.N1_25
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_25_101 : gapC PR1_25 3300 2584 U1_25 101 129 = true := by decide +kernel
theorem g1_25_524 : gapC PR1_25 3300 2584 U1_25 524 82 = true := by decide +kernel
end K8

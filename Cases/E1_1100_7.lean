import Cases.N1_1100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_1100_644 : gapC PR1_1100 3160 2534 U1_1100 644 218 = true := by decide +kernel
theorem g1_1100_0 : gapC PR1_1100 3160 2534 U1_1100 0 133 = true := by decide +kernel
end K8

import Cases.N1_12
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_12_1278 : gapC PR1_12 3307 2583 U1_12 1278 511 = true := by decide +kernel
theorem g1_12_0 : gapC PR1_12 3307 2583 U1_12 0 51 = true := by decide +kernel
end K8

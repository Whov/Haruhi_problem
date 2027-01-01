import Cases.N1_12
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_12_3563 : gapC PR1_12 3307 2583 U1_12 3563 560 = true := by decide +kernel
theorem g1_12_5757 : gapC PR1_12 3307 2583 U1_12 5757 3 = true := by decide +kernel
end K8

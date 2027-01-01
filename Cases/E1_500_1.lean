import Cases.N1_500
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_500_3424 : gapC PR1_500 3945 2862 U1_500 3424 1860 = true := by decide +kernel
theorem g1_500_5284 : gapC PR1_500 3945 2862 U1_500 5284 476 = true := by decide +kernel
end K8

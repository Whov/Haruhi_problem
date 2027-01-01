import Cases.N1_400
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_400_0 : gapC PR1_400 3230 2496 U1_400 0 248 = true := by decide +kernel
theorem g1_400_5652 : gapC PR1_400 3230 2496 U1_400 5652 108 = true := by decide +kernel
end K8

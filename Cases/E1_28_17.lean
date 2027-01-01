import Cases.N1_28
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_28_309 : gapC PR1_28 3195 2484 U1_28 309 64 = true := by decide +kernel
theorem g1_28_4400 : gapC PR1_28 3195 2484 U1_28 4400 415 = true := by decide +kernel
end K8

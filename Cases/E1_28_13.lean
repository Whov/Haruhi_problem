import Cases.N1_28
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_28_565 : gapC PR1_28 3195 2484 U1_28 565 65 = true := by decide +kernel
theorem g1_28_0 : gapC PR1_28 3195 2484 U1_28 0 51 = true := by decide +kernel
end K8

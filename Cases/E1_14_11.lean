import Cases.N1_14
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_14_51 : gapC PR1_14 3440 3248 U1_14 51 99 = true := by decide +kernel
theorem g1_14_0 : gapC PR1_14 3440 3248 U1_14 0 51 = true := by decide +kernel
end K8

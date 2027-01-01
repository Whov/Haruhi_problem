import Cases.N1_29
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_29_0 : gapC PR1_29 3650 2923 U1_29 0 204 = true := by decide +kernel
theorem g1_29_204 : gapC PR1_29 3650 2923 U1_29 204 158 = true := by decide +kernel
end K8

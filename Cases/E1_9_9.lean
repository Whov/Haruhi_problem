import Cases.N1_9
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_9_308 : gapC PR1_9 3125 2351 U1_9 308 138 = true := by decide +kernel
theorem g1_9_0 : gapC PR1_9 3125 2351 U1_9 0 79 = true := by decide +kernel
end K8

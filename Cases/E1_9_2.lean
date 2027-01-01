import Cases.N1_9
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_9_700 : gapC PR1_9 3125 2351 U1_9 700 235 = true := by decide +kernel
end K8

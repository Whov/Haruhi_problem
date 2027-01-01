import Cases.N1_9
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_9_4092 : gapC PR1_9 3125 2351 U1_9 4092 557 = true := by decide +kernel
theorem r1_9 : rightC 451 2064 PR1_9 3125 2351 U1_9 188 8252 873 = true := by decide +kernel
end K8

import Cases.N1_15
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_15_2371 : gapC PR1_15 3440 2569 U1_15 2371 764 = true := by decide +kernel
theorem r1_15 : rightC 451 2064 PR1_15 3440 2569 U1_15 188 23050 1111 = true := by decide +kernel
end K8

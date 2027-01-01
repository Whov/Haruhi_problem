import Cases.N1_19
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_19_1997 : gapC PR1_19 4000 2990 U1_19 1997 1026 = true := by decide +kernel
theorem r1_19 : rightC 451 2064 PR1_19 4000 2990 U1_19 188 49391 4234 = true := by decide +kernel
end K8

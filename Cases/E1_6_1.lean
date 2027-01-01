import Cases.N1_6
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_6_4332 : gapC PR1_6 4000 3419 U1_6 4332 1053 = true := by decide +kernel
theorem r1_6 : rightC 451 2064 PR1_6 4000 3419 U1_6 188 50001 2563 = true := by decide +kernel
end K8

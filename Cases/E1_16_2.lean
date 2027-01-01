import Cases.N1_16
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_16_0 : gapC PR1_16 4000 2979 U1_16 0 207 = true := by decide +kernel
theorem r1_16 : rightC 451 2064 PR1_16 4000 2979 U1_16 188 49380 4451 = true := by decide +kernel
end K8

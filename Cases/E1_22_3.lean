import Cases.N1_22
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_22_186 : gapC PR1_22 3650 2937 U1_22 186 192 = true := by decide +kernel
theorem r1_22 : rightC 451 2064 PR1_22 3650 2937 U1_22 188 33138 4060 = true := by decide +kernel
end K8

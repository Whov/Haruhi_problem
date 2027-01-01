import Cases.N1_2
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_2_3052 : gapC PR1_2 4035 3189 U1_2 3052 1211 = true := by decide +kernel
theorem r1_2 : rightC 451 2064 PR1_2 4035 3189 U1_2 1090 52420 3370 = true := by decide +kernel
end K8

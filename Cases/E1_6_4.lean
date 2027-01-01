import Cases.N1_6
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_6_3318 : gapC PR1_6 4000 3419 U1_6 3318 1014 = true := by decide +kernel
theorem g1_6_0 : gapC PR1_6 4000 3419 U1_6 0 241 = true := by decide +kernel
end K8

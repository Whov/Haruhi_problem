import Cases.N1_6
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_6_241 : gapC PR1_6 4000 3419 U1_6 241 238 = true := by decide +kernel
theorem g1_6_479 : gapC PR1_6 4000 3419 U1_6 479 206 = true := by decide +kernel
end K8

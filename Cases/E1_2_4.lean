import Cases.N1_2
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_2_4263 : gapC PR1_2 4035 3189 U1_2 4263 1288 = true := by decide +kernel
theorem g1_2_0 : gapC PR1_2 4035 3189 U1_2 0 340 = true := by decide +kernel
end K8

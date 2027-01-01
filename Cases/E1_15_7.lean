import Cases.N1_15
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_15_437 : gapC PR1_15 3440 2569 U1_15 437 174 = true := by decide +kernel
theorem g1_15_0 : gapC PR1_15 3440 2569 U1_15 0 161 = true := by decide +kernel
end K8

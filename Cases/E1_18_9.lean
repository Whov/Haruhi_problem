import Cases.N1_18
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_18_1669 : gapC PR1_18 3440 2755 U1_18 1669 569 = true := by decide +kernel
theorem g1_18_0 : gapC PR1_18 3440 2755 U1_18 0 112 = true := by decide +kernel
end K8

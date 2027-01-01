import Cases.N1_18
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_18_211 : gapC PR1_18 3440 2755 U1_18 211 118 = true := by decide +kernel
theorem g1_18_5373 : gapC PR1_18 3440 2755 U1_18 5373 387 = true := by decide +kernel
end K8

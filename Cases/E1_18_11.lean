import Cases.N1_18
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_18_329 : gapC PR1_18 3440 2755 U1_18 329 128 = true := by decide +kernel
theorem g1_18_515 : gapC PR1_18 3440 2755 U1_18 515 108 = true := by decide +kernel
end K8

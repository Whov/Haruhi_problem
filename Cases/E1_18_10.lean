import Cases.N1_18
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_18_112 : gapC PR1_18 3440 2755 U1_18 112 99 = true := by decide +kernel
theorem g1_18_457 : gapC PR1_18 3440 2755 U1_18 457 58 = true := by decide +kernel
end K8

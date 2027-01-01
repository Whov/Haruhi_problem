import Cases.N1_5
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_5_241 : gapC PR1_5 3300 2593 U1_5 241 107 = true := by decide +kernel
theorem g1_5_129 : gapC PR1_5 3300 2593 U1_5 129 112 = true := by decide +kernel
end K8

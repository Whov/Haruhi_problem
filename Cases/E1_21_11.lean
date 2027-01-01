import Cases.N1_21
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_21_245 : gapC PR1_21 3195 2824 U1_21 245 140 = true := by decide +kernel
theorem g1_21_104 : gapC PR1_21 3195 2824 U1_21 104 141 = true := by decide +kernel
end K8

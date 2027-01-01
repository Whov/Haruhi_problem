import Cases.N1_23
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_23_2246 : gapC PR1_23 4000 3042 U1_23 2246 1100 = true := by decide +kernel
theorem g1_23_250 : gapC PR1_23 4000 3042 U1_23 250 310 = true := by decide +kernel
end K8

import Cases.N1_23
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_23_3346 : gapC PR1_23 4000 3042 U1_23 3346 1182 = true := by decide +kernel
theorem g1_23_560 : gapC PR1_23 4000 3042 U1_23 560 523 = true := by decide +kernel
end K8

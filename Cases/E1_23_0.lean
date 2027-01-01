import Cases.N1_23
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_23_4528 : gapC PR1_23 4000 3042 U1_23 4528 1022 = true := by decide +kernel
theorem g1_23_5550 : gapC PR1_23 4000 3042 U1_23 5550 210 = true := by decide +kernel
end K8

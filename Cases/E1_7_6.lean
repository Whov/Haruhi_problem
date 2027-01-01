import Cases.N1_7
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_7_0 : gapC PR1_7 3650 2779 U1_7 0 150 = true := by decide +kernel
theorem g1_7_150 : gapC PR1_7 3650 2779 U1_7 150 159 = true := by decide +kernel
end K8

import Cases.N1_22
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_22_600 : gapC PR1_22 3650 2937 U1_22 600 399 = true := by decide +kernel
end K8

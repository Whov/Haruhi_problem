import Cases.N1_22
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_22_1816 : gapC PR1_22 3650 2937 U1_22 1816 962 = true := by decide +kernel
theorem g1_22_0 : gapC PR1_22 3650 2937 U1_22 0 186 = true := by decide +kernel
end K8

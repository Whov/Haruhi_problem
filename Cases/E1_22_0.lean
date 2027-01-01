import Cases.N1_22
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_22_999 : gapC PR1_22 3650 2937 U1_22 999 817 = true := by decide +kernel
end K8

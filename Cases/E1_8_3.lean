import Cases.N1_8
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_8_0 : gapC PR1_8 3650 2726 U1_8 0 317 = true := by decide +kernel
theorem g1_8_317 : gapC PR1_8 3650 2726 U1_8 317 320 = true := by decide +kernel
end K8

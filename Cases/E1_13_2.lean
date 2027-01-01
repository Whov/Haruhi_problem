import Cases.N1_13
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_13_3685 : gapC PR1_13 3945 3287 U1_13 3685 1640 = true := by decide +kernel
theorem g1_13_5325 : gapC PR1_13 3945 3287 U1_13 5325 435 = true := by decide +kernel
end K8

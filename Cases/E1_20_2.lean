import Cases.N1_20
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_20_3684 : gapC PR1_20 3945 3176 U1_20 3684 1963 = true := by decide +kernel
theorem g1_20_0 : gapC PR1_20 3945 3176 U1_20 0 501 = true := by decide +kernel
end K8

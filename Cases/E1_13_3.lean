import Cases.N1_13
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_13_2224 : gapC PR1_13 3945 3287 U1_13 2224 1461 = true := by decide +kernel
theorem g1_13_0 : gapC PR1_13 3945 3287 U1_13 0 346 = true := by decide +kernel
end K8

import Cases.N1_11020100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_11020100_2208 : gapC PR1_11020100 3160 2340 U1_11020100 2208 1209 = true := by decide +kernel
theorem g1_11020100_0 : gapC PR1_11020100 3160 2340 U1_11020100 0 246 = true := by decide +kernel
end K8

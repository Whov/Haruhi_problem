import Cases.N1_11020401
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_11020401_2592 : gapC PR1_11020401 3650 2656 U1_11020401 2592 1427 = true := by decide +kernel
theorem g1_11020401_0 : gapC PR1_11020401 3650 2656 U1_11020401 0 336 = true := by decide +kernel
end K8

import Cases.N1_11020401
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_11020401_880 : gapC PR1_11020401 3650 2656 U1_11020401 880 1712 = true := by decide +kernel
theorem r1_11020401 : rightC 451 2064 PR1_11020401 3650 2656 U1_11020401 333 32507 959 = true := by decide +kernel
end K8

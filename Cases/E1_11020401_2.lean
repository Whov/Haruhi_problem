import Cases.N1_11020401
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_11020401_4019 : gapC PR1_11020401 3650 2656 U1_11020401 4019 1563 = true := by decide +kernel
theorem h1_11020401 : headC INV 769 451 1 true p1_11020401 PR1_11020401 3650 2656 0 U1_11020401 333 959 2627350 32507 = true := by decide +kernel
end K8

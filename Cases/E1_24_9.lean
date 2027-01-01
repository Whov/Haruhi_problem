import Cases.N1_24
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_24_388 : gapC PR1_24 3440 2573 U1_24 388 140 = true := by decide +kernel
theorem g1_24_0 : gapC PR1_24 3440 2573 U1_24 0 125 = true := by decide +kernel
end K8

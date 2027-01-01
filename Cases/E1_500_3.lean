import Cases.N1_500
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_500_0 : gapC PR1_500 3945 2862 U1_500 0 479 = true := by decide +kernel
theorem r1_500 : rightC 451 2064 PR1_500 3945 2862 U1_500 86 82334 4892 = true := by decide +kernel
end K8

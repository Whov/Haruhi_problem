import Cases.N1_1100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_1100_300 : gapC PR1_1100 3160 2534 U1_1100 300 169 = true := by decide +kernel
theorem r1_1100 : rightC 451 2064 PR1_1100 3160 2534 U1_1100 988 10855 4528 = true := by decide +kernel
end K8

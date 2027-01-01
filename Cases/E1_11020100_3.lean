import Cases.N1_11020100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_11020100_522 : gapC PR1_11020100 3160 2340 U1_11020100 522 576 = true := by decide +kernel
theorem r1_11020100 : rightC 451 2064 PR1_11020100 3160 2340 U1_11020100 784 10341 1925 = true := by decide +kernel
end K8

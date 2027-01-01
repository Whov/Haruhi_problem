import Cases.N1_50404010101010101
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_50404010101010101_0 : gapC PR1_50404010101010101 3945 3409 U1_50404010101010101 0 399 = true := by decide +kernel
theorem r1_50404010101010101_10 : S1_50404010101010101_10.all (fun s => rightC 451 2064 PR1_50404010101010101 3945 3409 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

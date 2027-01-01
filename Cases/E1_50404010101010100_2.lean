import Cases.N1_50404010101010100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_50404010101010100_1979 : gapC PR1_50404010101010100 3945 3432 U1_50404010101010100 1979 3781 = true := by decide +kernel
theorem r1_50404010101010100_3 : S1_50404010101010100_3.all (fun s => rightC 451 2064 PR1_50404010101010100 3945 3432 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

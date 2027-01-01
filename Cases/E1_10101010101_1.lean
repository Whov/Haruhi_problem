import Cases.N1_10101010101
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_10101010101_2332 : gapC PR1_10101010101 3230 2415 U1_10101010101 2332 1683 = true := by decide +kernel
theorem r1_10101010101_2 : S1_10101010101_2.all (fun s => rightC 451 2064 PR1_10101010101 3230 2415 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

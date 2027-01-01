import Cases.N1_10101010100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_10101010100_565 : gapC PR1_10101010100 3650 2791 U1_10101010100 565 1925 = true := by decide +kernel
theorem r1_10101010100_0 : S1_10101010100_0.all (fun s => rightC 451 2064 PR1_10101010100 3650 2791 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

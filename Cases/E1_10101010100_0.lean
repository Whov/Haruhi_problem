import Cases.N1_10101010100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_10101010100_2490 : gapC PR1_10101010100 3650 2791 U1_10101010100 2490 2353 = true := by decide +kernel
theorem h1_10101010100 : headC INV 769 451 1 true p1_10101010100 PR1_10101010100 3650 2791 1861 U1_10101010100 580 680 2598200 34453 = true := by decide +kernel
theorem r1_10101010100_1 : S1_10101010100_1.all (fun s => rightC 451 2064 PR1_10101010100 3650 2791 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

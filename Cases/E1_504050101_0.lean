import Cases.N1_504050101
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504050101_2467 : gapC PR1_504050101 4000 3110 U1_504050101 2467 2267 = true := by decide +kernel
theorem h1_504050101 : headC INV 769 451 1 true p1_504050101 PR1_504050101 4000 3110 2401 U1_504050101 231 63 2850600 50912 = true := by decide +kernel
theorem r1_504050101_1 : S1_504050101_1.all (fun s => rightC 451 2064 PR1_504050101 4000 3110 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

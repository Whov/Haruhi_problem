import Cases.N1_50403020100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_50403020100_432 : gapC PR1_50403020100 3910 3623 U1_50403020100 432 228 = true := by decide +kernel
theorem r1_50403020100_3 : S1_50403020100_3.all (fun s => rightC 451 2064 PR1_50403020100 3910 3623 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem h1_50403020100 : headC INV 769 451 1 true p1_50403020100 PR1_50403020100 3910 3623 3570 U1_50403020100 580 4228 2692680 129714 = true := by decide +kernel
end K8

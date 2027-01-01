import Cases.N1_501
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem h1_501 : headC INV 769 451 1 true p1_501 PR1_501 3650 2997 1764 U1_501 988 4887 2655400 35762 = true := by decide +kernel
theorem r1_501_0 : S1_501_0.all (fun s => rightC 451 2064 PR1_501 3650 2997 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem r1_501_8 : S1_501_8.all (fun s => rightC 451 2064 PR1_501 3650 2997 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

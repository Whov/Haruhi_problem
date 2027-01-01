import Cases.N1_1
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem r1_1_12 : S1_1_12.all (fun s => rightC 451 2064 PR1_1 4035 3128 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem r1_1_3 : S1_1_3.all (fun s => rightC 451 2064 PR1_1 4035 3128 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem h1_1 : headC INV 769 451 1 true p1_1 PR1_1 4035 3128 2281 U1_1 188 3368 2937880 53430 = true := by decide +kernel
end K8

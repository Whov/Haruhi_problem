import Cases.N1_5040201010200
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem r1_5040201010200_6 : S1_5040201010200_6.all (fun s => rightC 451 2064 PR1_5040201010200 3910 2789 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem r1_5040201010200_5 : S1_5040201010200_5.all (fun s => rightC 451 2064 PR1_5040201010200 3910 2789 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem h1_5040201010200 : headC INV 769 451 1 true p1_5040201010200 PR1_5040201010200 3910 2789 2161 U1_5040201010200 929 4608 2677290 127221 = true := by decide +kernel
end K8

import Cases.N1_5040201010200
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem r1_5040201010200_1 : S1_5040201010200_1.all (fun s => rightC 451 2064 PR1_5040201010200 3910 2789 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem r1_5040201010200_4 : S1_5040201010200_4.all (fun s => rightC 451 2064 PR1_5040201010200 3910 2789 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

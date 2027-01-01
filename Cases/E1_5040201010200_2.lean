import Cases.N1_5040201010200
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem r1_5040201010200_0 : S1_5040201010200_0.all (fun s => rightC 451 2064 PR1_5040201010200 3910 2789 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem r1_5040201010200_2 : S1_5040201010200_2.all (fun s => rightC 451 2064 PR1_5040201010200 3910 2789 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem g1_5040201010200_2988 : gapC PR1_5040201010200 3910 2789 U1_5040201010200 2988 2772 = true := by decide +kernel
end K8

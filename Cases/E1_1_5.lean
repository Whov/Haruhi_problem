import Cases.N1_1
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem r1_1_1 : S1_1_1.all (fun s => rightC 451 2064 PR1_1 4035 3128 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem r1_1_14 : S1_1_14.all (fun s => rightC 451 2064 PR1_1 4035 3128 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem r1_1_20 : S1_1_20.all (fun s => rightC 451 2064 PR1_1 4035 3128 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

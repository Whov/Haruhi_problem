import Cases.N1_50405030300
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem r1_50405030300_1 : S1_50405030300_1.all (fun s => rightC 451 2064 PR1_50405030300 3880 2799 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem r1_50405030300_2 : S1_50405030300_2.all (fun s => rightC 451 2064 PR1_50405030300 3880 2799 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

import Cases.N1_50405030300
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_50405030300_0 : gapC PR1_50405030300 3880 2799 U1_50405030300 0 1548 = true := by decide +kernel
theorem r1_50405030300_7 : S1_50405030300_7.all (fun s => rightC 451 2064 PR1_50405030300 3880 2799 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

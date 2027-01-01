import Cases.N1_50405030300
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_50405030300_1548 : gapC PR1_50405030300 3880 2799 U1_50405030300 1548 4212 = true := by decide +kernel
theorem r1_50405030300_6 : S1_50405030300_6.all (fun s => rightC 451 2064 PR1_50405030300 3880 2799 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

import Cases.N1_5
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_5_2220 : gapC PR1_5 3300 2593 U1_5 2220 653 = true := by decide +kernel
theorem r1_5_1 : S1_5_1.all (fun s => rightC 451 2064 PR1_5 3300 2593 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

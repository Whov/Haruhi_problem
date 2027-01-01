import Cases.N1_12
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_12_2269 : gapC PR1_12 3307 2583 U1_12 2269 713 = true := by decide +kernel
theorem r1_12_1 : S1_12_1.all (fun s => rightC 451 2064 PR1_12 3307 2583 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

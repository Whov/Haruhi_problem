import Cases.N1_28
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_28_2090 : gapC PR1_28 3195 2484 U1_28 2090 551 = true := by decide +kernel
theorem r1_28_2 : S1_28_2.all (fun s => rightC 451 2064 PR1_28 3195 2484 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

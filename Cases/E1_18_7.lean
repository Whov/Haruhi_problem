import Cases.N1_18
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_18_3543 : gapC PR1_18 3440 2755 U1_18 3543 602 = true := by decide +kernel
theorem r1_18_0 : S1_18_0.all (fun s => rightC 451 2064 PR1_18 3440 2755 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

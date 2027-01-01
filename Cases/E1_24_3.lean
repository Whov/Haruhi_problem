import Cases.N1_24
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_24_3672 : gapC PR1_24 3440 2573 U1_24 3672 723 = true := by decide +kernel
theorem r1_24_1 : S1_24_1.all (fun s => rightC 451 2064 PR1_24 3440 2573 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

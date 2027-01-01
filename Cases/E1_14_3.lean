import Cases.N1_14
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_14_3424 : gapC PR1_14 3440 3248 U1_14 3424 545 = true := by decide +kernel
theorem r1_14_2 : S1_14_2.all (fun s => rightC 451 2064 PR1_14 3440 3248 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

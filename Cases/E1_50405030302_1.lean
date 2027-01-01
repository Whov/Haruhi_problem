import Cases.N1_50405030302
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_50405030302_1917 : gapC PR1_50405030302 3055 2358 U1_50405030302 1917 1459 = true := by decide +kernel
theorem r1_50405030302_2 : S1_50405030302_2.all (fun s => rightC 451 2064 PR1_50405030302 3055 2358 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

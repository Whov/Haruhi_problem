import Cases.N1_25
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_25_2421 : gapC PR1_25 3300 2584 U1_25 2421 507 = true := by decide +kernel
theorem r1_25_1 : S1_25_1.all (fun s => rightC 451 2064 PR1_25 3300 2584 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

import Cases.N1_400
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_400_4692 : gapC PR1_400 3230 2496 U1_400 4692 960 = true := by decide +kernel
theorem r1_400_0 : S1_400_0.all (fun s => rightC 451 2064 PR1_400 3230 2496 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

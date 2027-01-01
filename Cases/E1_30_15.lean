import Cases.N1_30
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_30_172 : gapC PR1_30 2978 2270 U1_30 172 39 = true := by decide +kernel
theorem r1_30_1 : S1_30_1.all (fun s => rightC 451 2064 PR1_30 2978 2270 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

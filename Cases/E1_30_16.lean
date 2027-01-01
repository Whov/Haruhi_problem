import Cases.N1_30
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_30_1638 : gapC PR1_30 2978 2270 U1_30 1638 184 = true := by decide +kernel
theorem r1_30_0 : S1_30_0.all (fun s => rightC 451 2064 PR1_30 2978 2270 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

import Cases.N1_5040102010101
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_5040102010101_403 : gapC PR1_5040102010101 3300 2347 U1_5040102010101 403 841 = true := by decide +kernel
theorem r1_5040102010101_0 : S1_5040102010101_0.all (fun s => rightC 451 2064 PR1_5040102010101 3300 2347 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

import Cases.N1_5040102020103
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_5040102020103_2995 : gapC PR1_5040102020103 3230 2404 U1_5040102020103 2995 1938 = true := by decide +kernel
theorem r1_5040102020103_1 : S1_5040102020103_1.all (fun s => rightC 451 2064 PR1_5040102020103 3230 2404 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

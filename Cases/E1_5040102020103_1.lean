import Cases.N1_5040102020103
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_5040102020103_397 : gapC PR1_5040102020103 3230 2404 U1_5040102020103 397 866 = true := by decide +kernel
theorem r1_5040102020103_2 : S1_5040102020103_2.all (fun s => rightC 451 2064 PR1_5040102020103 3230 2404 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

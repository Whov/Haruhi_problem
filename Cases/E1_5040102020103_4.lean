import Cases.N1_5040102020103
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem h1_5040102020103 : headC INV 769 451 1 true p1_5040102020103 PR1_5040102020103 3230 2404 1141 U1_5040102020103 1380 304 2301040 15186 = true := by decide +kernel
theorem r1_5040102020103_0 : S1_5040102020103_0.all (fun s => rightC 451 2064 PR1_5040102020103 3230 2404 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

import Cases.N1_5040102020100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem r1_5040102020100_2 : S1_5040102020100_2.all (fun s => rightC 451 2064 PR1_5040102020100 3880 2922 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem r1_5040102020100_5 : S1_5040102020100_5.all (fun s => rightC 451 2064 PR1_5040102020100 3880 2922 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem h1_5040102020100 : headC INV 769 451 1 true p1_5040102020100 PR1_5040102020100 3880 2922 2253 U1_5040102020100 478 323 2630880 152376 = true := by decide +kernel
end K8

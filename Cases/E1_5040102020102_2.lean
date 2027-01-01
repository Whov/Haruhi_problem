import Cases.N1_5040102020102
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem r1_5040102020102_0 : S1_5040102020102_0.all (fun s => rightC 451 2064 PR1_5040102020102 3945 3189 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem r1_5040102020102_3 : S1_5040102020102_3.all (fun s => rightC 451 2064 PR1_5040102020102 3945 3189 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem h1_5040102020102 : headC INV 769 451 1 true p1_5040102020102 PR1_5040102020102 3945 3189 2521 U1_5040102020102 478 302 2724840 105491 = true := by decide +kernel
end K8

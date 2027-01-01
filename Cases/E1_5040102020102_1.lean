import Cases.N1_5040102020102
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_5040102020102_1525 : gapC PR1_5040102020102 3945 3189 U1_5040102020102 1525 4235 = true := by decide +kernel
theorem r1_5040102020102_4 : S1_5040102020102_4.all (fun s => rightC 451 2064 PR1_5040102020102 3945 3189 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

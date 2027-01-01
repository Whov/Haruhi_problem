import Cases.N1_5040102020100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem r1_5040102020100_0 : S1_5040102020100_0.all (fun s => rightC 451 2064 PR1_5040102020100 3880 2922 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem r1_5040102020100_3 : S1_5040102020100_3.all (fun s => rightC 451 2064 PR1_5040102020100 3880 2922 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem g1_5040102020100_4445 : gapC PR1_5040102020100 3880 2922 U1_5040102020100 4445 1315 = true := by decide +kernel
end K8

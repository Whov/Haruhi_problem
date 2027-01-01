import Cases.N1_5040102020100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_5040102020100_0 : gapC PR1_5040102020100 3880 2922 U1_5040102020100 0 636 = true := by decide +kernel
theorem r1_5040102020100_6 : S1_5040102020100_6.all (fun s => rightC 451 2064 PR1_5040102020100 3880 2922 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

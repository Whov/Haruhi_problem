import Cases.N1_502
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_502_3950 : gapC PR1_502 4000 3044 U1_502 3950 1576 = true := by decide +kernel
theorem r1_502_1 : S1_502_1.all (fun s => rightC 451 2064 PR1_502 4000 3044 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

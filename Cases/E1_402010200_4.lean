import Cases.N1_402010200
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_402010200_2297 : gapC PR1_402010200 3230 2464 U1_402010200 2297 1497 = true := by decide +kernel
theorem r1_402010200_3 : S1_402010200_3.all (fun s => rightC 451 2064 PR1_402010200 3230 2464 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

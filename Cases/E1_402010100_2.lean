import Cases.N1_402010100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_402010100_377 : gapC PR1_402010100 3405 2473 U1_402010100 377 362 = true := by decide +kernel
theorem r1_402010100_1 : S1_402010100_1.all (fun s => rightC 451 2064 PR1_402010100 3405 2473 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

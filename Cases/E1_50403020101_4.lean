import Cases.N1_50403020101
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_50403020101_1398 : gapC PR1_50403020101 3055 2374 U1_50403020101 1398 1362 = true := by decide +kernel
theorem r1_50403020101_3 : S1_50403020101_3.all (fun s => rightC 451 2064 PR1_50403020101 3055 2374 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

import Cases.N1_501
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_501_3283 : gapC PR1_501 3650 2997 U1_501 3283 1452 = true := by decide +kernel
theorem r1_501_1 : S1_501_1.all (fun s => rightC 451 2064 PR1_501 3650 2997 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

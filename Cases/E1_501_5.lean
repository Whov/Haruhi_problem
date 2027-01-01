import Cases.N1_501
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_501_4735 : gapC PR1_501 3650 2997 U1_501 4735 1025 = true := by decide +kernel
theorem r1_501_4 : S1_501_4.all (fun s => rightC 451 2064 PR1_501 3650 2997 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

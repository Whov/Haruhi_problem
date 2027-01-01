import Cases.N1_504030100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504030100_860 : gapC PR1_504030100 3650 2616 U1_504030100 860 1614 = true := by decide +kernel
theorem r1_504030100_2 : S1_504030100_2.all (fun s => rightC 451 2064 PR1_504030100 3650 2616 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

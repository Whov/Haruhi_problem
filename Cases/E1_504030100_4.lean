import Cases.N1_504030100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504030100_4116 : gapC PR1_504030100 3650 2616 U1_504030100 4116 1644 = true := by decide +kernel
theorem r1_504030100_0 : S1_504030100_0.all (fun s => rightC 451 2064 PR1_504030100 3650 2616 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

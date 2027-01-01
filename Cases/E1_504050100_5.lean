import Cases.N1_504050100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504050100_4565 : gapC PR1_504050100 3230 2373 U1_504050100 4565 1195 = true := by decide +kernel
theorem r1_504050100_0 : S1_504050100_0.all (fun s => rightC 451 2064 PR1_504050100 3230 2373 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

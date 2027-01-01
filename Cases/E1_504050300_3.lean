import Cases.N1_504050300
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504050300_259 : gapC PR1_504050300 3405 2924 U1_504050300 259 264 = true := by decide +kernel
theorem r1_504050300_1 : S1_504050300_1.all (fun s => rightC 451 2064 PR1_504050300 3405 2924 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

import Cases.N1_504050300
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem h1_504050300 : headC INV 769 451 1 true p1_504050300 PR1_504050300 3405 2924 1699 U1_504050300 682 3438 2446250 23594 = true := by decide +kernel
theorem r1_504050300_13 : S1_504050300_13.all (fun s => rightC 451 2064 PR1_504050300 3405 2924 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

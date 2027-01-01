import Cases.N1_504050303
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem h1_504050303 : headC INV 769 451 1 true p1_504050303 PR1_504050303 3945 3259 1801 U1_504050303 231 384 2779335 81906 = true := by decide +kernel
theorem r1_504050303_1 : S1_504050303_1.all (fun s => rightC 451 2064 PR1_504050303 3945 3259 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

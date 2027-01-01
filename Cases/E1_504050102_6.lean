import Cases.N1_504050102
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem h1_504050102 : headC INV 769 451 1 true p1_504050102 PR1_504050102 3230 2419 1499 U1_504050102 682 3142 2327500 14939 = true := by decide +kernel
theorem r1_504050102_2 : S1_504050102_2.all (fun s => rightC 451 2064 PR1_504050102 3230 2419 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

import Cases.N1_504050102
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504050102_2378 : gapC PR1_504050102 3230 2419 U1_504050102 2378 1355 = true := by decide +kernel
theorem r1_504050102_4 : S1_504050102_4.all (fun s => rightC 451 2064 PR1_504050102 3230 2419 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

import Cases.N1_504050400
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504050400_368 : gapC PR1_504050400 3230 2340 U1_504050400 368 297 = true := by decide +kernel
theorem r1_504050400_1 : S1_504050400_1.all (fun s => rightC 451 2064 PR1_504050400 3230 2340 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

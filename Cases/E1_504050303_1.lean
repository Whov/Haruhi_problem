import Cases.N1_504050303
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504050303_635 : gapC PR1_504050303 3945 3259 U1_504050303 635 2844 = true := by decide +kernel
theorem r1_504050303_5 : S1_504050303_5.all (fun s => rightC 451 2064 PR1_504050303 3945 3259 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

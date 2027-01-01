import Cases.N1_504050303
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504050303_3479 : gapC PR1_504050303 3945 3259 U1_504050303 3479 2281 = true := by decide +kernel
theorem r1_504050303_3 : S1_504050303_3.all (fun s => rightC 451 2064 PR1_504050303 3945 3259 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

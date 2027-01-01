import Cases.N1_21
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_21_1168 : gapC PR1_21 3195 2824 U1_21 1168 543 = true := by decide +kernel
theorem r1_21_0 : S1_21_0.all (fun s => rightC 451 2064 PR1_21 3195 2824 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

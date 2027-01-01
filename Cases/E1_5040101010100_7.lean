import Cases.N1_5040101010100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem r1_5040101010100_3 : S1_5040101010100_3.all (fun s => rightC 451 2064 PR1_5040101010100 3945 3214 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem g1_5040101010100_5073 : gapC PR1_5040101010100 3945 3214 U1_5040101010100 5073 687 = true := by decide +kernel
end K8

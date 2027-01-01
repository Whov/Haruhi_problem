import Cases.N1_5040101010100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem r1_5040101010100_2 : S1_5040101010100_2.all (fun s => rightC 451 2064 PR1_5040101010100 3945 3214 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

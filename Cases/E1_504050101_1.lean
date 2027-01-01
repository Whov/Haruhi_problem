import Cases.N1_504050101
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504050101_582 : gapC PR1_504050101 4000 3110 U1_504050101 582 1885 = true := by decide +kernel
theorem r1_504050101_0 : S1_504050101_0.all (fun s => rightC 451 2064 PR1_504050101 4000 3110 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem tr1_504050101 : topR 451 2064 PR1_504050101 4000 3110 (S1_504050101_0 ++ (S1_504050101_1)) 300 U1_504050101 231 50912 63 = true := by decide +kernel
theorem tf1_504050101 : (S1_504050101_0 ++ (S1_504050101_1)).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

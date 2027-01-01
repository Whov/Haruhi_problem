import Cases.N1_10101010101
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_10101010101_0 : gapC PR1_10101010101 3230 2415 U1_10101010101 0 323 = true := by decide +kernel
theorem r1_10101010101_3 : S1_10101010101_3.all (fun s => rightC 451 2064 PR1_10101010101 3230 2415 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem g1_10101010101_5558 : gapC PR1_10101010101 3230 2415 U1_10101010101 5558 202 = true := by decide +kernel
theorem tr1_10101010101 : topR 451 2064 PR1_10101010101 3230 2415 (S1_10101010101_0 ++ (S1_10101010101_1 ++ (S1_10101010101_2 ++ (S1_10101010101_3)))) 300 U1_10101010101 580 14577 2338 = true := by decide +kernel
theorem tf1_10101010101 : (S1_10101010101_0 ++ (S1_10101010101_1 ++ (S1_10101010101_2 ++ (S1_10101010101_3)))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

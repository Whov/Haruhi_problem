import Cases.N1_5
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_5_643 : gapC PR1_5 3300 2593 U1_5 643 343 = true := by decide +kernel
theorem tr1_5 : topR 451 2064 PR1_5 3300 2593 (S1_5_0 ++ (S1_5_1)) 300 U1_5 1090 17594 422 = true := by decide +kernel
theorem tf1_5 : (S1_5_0 ++ (S1_5_1)).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

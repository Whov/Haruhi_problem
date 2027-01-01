import Cases.N1_25
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_25_2928 : gapC PR1_25 3300 2584 U1_25 2928 615 = true := by decide +kernel
theorem tr1_25 : topR 451 2064 PR1_25 3300 2584 (S1_25_0 ++ (S1_25_1 ++ (S1_25_2))) 300 U1_25 1090 17585 2535 = true := by decide +kernel
theorem tf1_25 : (S1_25_0 ++ (S1_25_1 ++ (S1_25_2))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

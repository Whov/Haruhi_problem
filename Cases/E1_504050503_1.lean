import Cases.N1_504050503
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504050503_3690 : gapC PR1_504050503 3055 2129 U1_504050503 3690 1292 = true := by decide +kernel
theorem tr1_504050503 : topR 451 2064 PR1_504050503 3055 2129 (S1_504050503_0 ++ (S1_504050503_1 ++ (S1_504050503_2 ++ (S1_504050503_3)))) 300 U1_504050503 1584 6911 2418 = true := by decide +kernel
theorem tf1_504050503 : (S1_504050503_0 ++ (S1_504050503_1 ++ (S1_504050503_2 ++ (S1_504050503_3)))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

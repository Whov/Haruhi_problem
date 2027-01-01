import Cases.N1_50403020101
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_50403020101_0 : gapC PR1_50403020101 3055 2374 U1_50403020101 0 332 = true := by decide +kernel
theorem tr1_50403020101 : topR 451 2064 PR1_50403020101 3055 2374 (S1_50403020101_0 ++ (S1_50403020101_1 ++ (S1_50403020101_2 ++ (S1_50403020101_3 ++ (S1_50403020101_4 ++ (S1_50403020101_5 ++ (S1_50403020101_6))))))) 300 U1_50403020101 580 6756 4569 = true := by decide +kernel
theorem tf1_50403020101 : (S1_50403020101_0 ++ (S1_50403020101_1 ++ (S1_50403020101_2 ++ (S1_50403020101_3 ++ (S1_50403020101_4 ++ (S1_50403020101_5 ++ (S1_50403020101_6))))))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

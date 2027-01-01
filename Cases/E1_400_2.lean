import Cases.N1_400
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_400_495 : gapC PR1_400 3230 2496 U1_400 495 329 = true := by decide +kernel
theorem tr1_400 : topR 451 2064 PR1_400 3230 2496 (S1_400_0 ++ (S1_400_1 ++ (S1_400_2 ++ (S1_400_3 ++ (S1_400_4))))) 300 U1_400 86 14458 2198 = true := by decide +kernel
theorem tf1_400 : (S1_400_0 ++ (S1_400_1 ++ (S1_400_2 ++ (S1_400_3 ++ (S1_400_4))))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

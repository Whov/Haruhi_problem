import Cases.N1_504050400
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504050400_3497 : gapC PR1_504050400 3230 2340 U1_504050400 3497 1542 = true := by decide +kernel
theorem tr1_504050400 : topR 451 2064 PR1_504050400 3230 2340 (S1_504050400_0 ++ (S1_504050400_1)) 300 U1_504050400 231 14484 3570 = true := by decide +kernel
theorem tf1_504050400 : (S1_504050400_0 ++ (S1_504050400_1)).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

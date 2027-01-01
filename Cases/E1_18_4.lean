import Cases.N1_18
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_18_4785 : gapC PR1_18 3440 2755 U1_18 4785 588 = true := by decide +kernel
theorem tr1_18 : topR 451 2064 PR1_18 3440 2755 (S1_18_0 ++ (S1_18_1)) 300 U1_18 1090 24276 1436 = true := by decide +kernel
theorem tf1_18 : (S1_18_0 ++ (S1_18_1)).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

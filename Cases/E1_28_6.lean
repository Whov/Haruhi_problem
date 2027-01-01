import Cases.N1_28
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_28_4815 : gapC PR1_28 3195 2484 U1_28 4815 485 = true := by decide +kernel
theorem tr1_28 : topR 451 2064 PR1_28 3195 2484 (S1_28_0 ++ (S1_28_1 ++ (S1_28_2 ++ (S1_28_3)))) 300 U1_28 1090 12595 1738 = true := by decide +kernel
theorem tf1_28 : (S1_28_0 ++ (S1_28_1 ++ (S1_28_2 ++ (S1_28_3)))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

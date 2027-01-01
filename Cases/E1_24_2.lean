import Cases.N1_24
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_24_2270 : gapC PR1_24 3440 2573 U1_24 2270 665 = true := by decide +kernel
theorem tr1_24 : topR 451 2064 PR1_24 3440 2573 (S1_24_0 ++ (S1_24_1)) 300 U1_24 188 23054 2540 = true := by decide +kernel
theorem tf1_24 : (S1_24_0 ++ (S1_24_1)).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

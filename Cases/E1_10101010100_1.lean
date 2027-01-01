import Cases.N1_10101010100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_10101010100_0 : gapC PR1_10101010100 3650 2791 U1_10101010100 0 565 = true := by decide +kernel
theorem g1_10101010100_4843 : gapC PR1_10101010100 3650 2791 U1_10101010100 4843 917 = true := by decide +kernel
theorem tr1_10101010100 : topR 451 2064 PR1_10101010100 3650 2791 (S1_10101010100_0 ++ (S1_10101010100_1)) 300 U1_10101010100 580 34453 680 = true := by decide +kernel
theorem tf1_10101010100 : (S1_10101010100_0 ++ (S1_10101010100_1)).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

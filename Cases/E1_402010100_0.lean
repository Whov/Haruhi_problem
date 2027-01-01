import Cases.N1_402010100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_402010100_739 : gapC PR1_402010100 3405 2473 U1_402010100 739 1416 = true := by decide +kernel
theorem tr1_402010100 : topR 451 2064 PR1_402010100 3405 2473 (S1_402010100_0 ++ (S1_402010100_1)) 300 U1_402010100 682 22987 3719 = true := by decide +kernel
theorem tf1_402010100 : (S1_402010100_0 ++ (S1_402010100_1)).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

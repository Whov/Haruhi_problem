import Cases.N1_504030100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504030100_372 : gapC PR1_504030100 3650 2616 U1_504030100 372 488 = true := by decide +kernel
theorem tr1_504030100 : topR 451 2064 PR1_504030100 3650 2616 (S1_504030100_0 ++ (S1_504030100_1 ++ (S1_504030100_2))) 300 U1_504030100 682 34533 2185 = true := by decide +kernel
theorem tf1_504030100 : (S1_504030100_0 ++ (S1_504030100_1 ++ (S1_504030100_2))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

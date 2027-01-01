import Cases.N1_30
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_30_5036 : gapC PR1_30 2978 2270 U1_30 5036 336 = true := by decide +kernel
theorem tr1_30 : topR 451 2064 PR1_30 2978 2270 (S1_30_0 ++ (S1_30_1 ++ (S1_30_2))) 300 U1_30 1090 2275 2771 = true := by decide +kernel
theorem tf1_30 : (S1_30_0 ++ (S1_30_1 ++ (S1_30_2))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

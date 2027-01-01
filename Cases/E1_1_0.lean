import Cases.N1_1
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem tr1_1 : topR 451 2064 PR1_1 4035 3128 (S1_1_0 ++ (S1_1_1 ++ (S1_1_2 ++ (S1_1_3 ++ (S1_1_4 ++ (S1_1_5 ++ (S1_1_6 ++ (S1_1_7 ++ (S1_1_8 ++ (S1_1_9 ++ (S1_1_10 ++ (S1_1_11 ++ (S1_1_12 ++ (S1_1_13 ++ (S1_1_14 ++ (S1_1_15 ++ (S1_1_16 ++ (S1_1_17 ++ (S1_1_18 ++ (S1_1_19 ++ (S1_1_20 ++ (S1_1_21)))))))))))))))))))))) 300 U1_1 188 53430 3368 = true := by decide +kernel
theorem tf1_1 : (S1_1_0 ++ (S1_1_1 ++ (S1_1_2 ++ (S1_1_3 ++ (S1_1_4 ++ (S1_1_5 ++ (S1_1_6 ++ (S1_1_7 ++ (S1_1_8 ++ (S1_1_9 ++ (S1_1_10 ++ (S1_1_11 ++ (S1_1_12 ++ (S1_1_13 ++ (S1_1_14 ++ (S1_1_15 ++ (S1_1_16 ++ (S1_1_17 ++ (S1_1_18 ++ (S1_1_19 ++ (S1_1_20 ++ (S1_1_21)))))))))))))))))))))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

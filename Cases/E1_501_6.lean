import Cases.N1_501
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem tr1_501 : topR 451 2064 PR1_501 3650 2997 (S1_501_0 ++ (S1_501_1 ++ (S1_501_2 ++ (S1_501_3 ++ (S1_501_4 ++ (S1_501_5 ++ (S1_501_6 ++ (S1_501_7 ++ (S1_501_8))))))))) 300 U1_501 988 35762 4887 = true := by decide +kernel
theorem tf1_501 : (S1_501_0 ++ (S1_501_1 ++ (S1_501_2 ++ (S1_501_3 ++ (S1_501_4 ++ (S1_501_5 ++ (S1_501_6 ++ (S1_501_7 ++ (S1_501_8))))))))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
theorem r1_501_2 : S1_501_2.all (fun s => rightC 451 2064 PR1_501 3650 2997 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

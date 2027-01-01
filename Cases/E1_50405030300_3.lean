import Cases.N1_50405030300
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem r1_50405030300_3 : S1_50405030300_3.all (fun s => rightC 451 2064 PR1_50405030300 3880 2799 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem r1_50405030300_5 : S1_50405030300_5.all (fun s => rightC 451 2064 PR1_50405030300 3880 2799 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem tr1_50405030300 : topR 451 2064 PR1_50405030300 3880 2799 (S1_50405030300_0 ++ (S1_50405030300_1 ++ (S1_50405030300_2 ++ (S1_50405030300_3 ++ (S1_50405030300_4 ++ (S1_50405030300_5 ++ (S1_50405030300_6 ++ (S1_50405030300_7 ++ (S1_50405030300_8))))))))) 300 U1_50405030300 580 152126 1036 = true := by decide +kernel
theorem tf1_50405030300 : (S1_50405030300_0 ++ (S1_50405030300_1 ++ (S1_50405030300_2 ++ (S1_50405030300_3 ++ (S1_50405030300_4 ++ (S1_50405030300_5 ++ (S1_50405030300_6 ++ (S1_50405030300_7 ++ (S1_50405030300_8))))))))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

import Cases.N1_504050303
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem tr1_504050303 : topR 451 2064 PR1_504050303 3945 3259 (S1_504050303_0 ++ (S1_504050303_1 ++ (S1_504050303_2 ++ (S1_504050303_3 ++ (S1_504050303_4 ++ (S1_504050303_5 ++ (S1_504050303_6 ++ (S1_504050303_7 ++ (S1_504050303_8 ++ (S1_504050303_9 ++ (S1_504050303_10))))))))))) 300 U1_504050303 231 81906 384 = true := by decide +kernel
theorem tf1_504050303 : (S1_504050303_0 ++ (S1_504050303_1 ++ (S1_504050303_2 ++ (S1_504050303_3 ++ (S1_504050303_4 ++ (S1_504050303_5 ++ (S1_504050303_6 ++ (S1_504050303_7 ++ (S1_504050303_8 ++ (S1_504050303_9 ++ (S1_504050303_10))))))))))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
theorem r1_504050303_2 : S1_504050303_2.all (fun s => rightC 451 2064 PR1_504050303 3945 3259 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

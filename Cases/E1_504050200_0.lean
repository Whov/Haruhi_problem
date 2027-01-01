import Cases.N1_504050200
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504050200_2120 : gapC PR1_504050200 3230 2295 U1_504050200 2120 1481 = true := by decide +kernel
theorem r1_504050200_2 : S1_504050200_2.all (fun s => rightC 451 2064 PR1_504050200 3230 2295 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem tr1_504050200 : topR 451 2064 PR1_504050200 3230 2295 (S1_504050200_0 ++ (S1_504050200_1 ++ (S1_504050200_2))) 300 U1_504050200 231 14232 419 = true := by decide +kernel
theorem tf1_504050200 : (S1_504050200_0 ++ (S1_504050200_1 ++ (S1_504050200_2))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

import Cases.N1_504050500
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504050500_2790 : gapC PR1_504050500 3230 2322 U1_504050500 2790 1178 = true := by decide +kernel
theorem tr1_504050500 : topR 451 2064 PR1_504050500 3230 2322 (S1_504050500_0 ++ (S1_504050500_1 ++ (S1_504050500_2 ++ (S1_504050500_3 ++ (S1_504050500_4 ++ (S1_504050500_5)))))) 300 U1_504050500 682 14509 2458 = true := by decide +kernel
theorem tf1_504050500 : (S1_504050500_0 ++ (S1_504050500_1 ++ (S1_504050500_2 ++ (S1_504050500_3 ++ (S1_504050500_4 ++ (S1_504050500_5)))))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
theorem r1_504050500_5 : S1_504050500_5.all (fun s => rightC 451 2064 PR1_504050500 3230 2322 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

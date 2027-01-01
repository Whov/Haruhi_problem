import Cases.N1_504050100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504050100_311 : gapC PR1_504050100 3230 2373 U1_504050100 311 312 = true := by decide +kernel
theorem tr1_504050100 : topR 451 2064 PR1_504050100 3230 2373 (S1_504050100_0 ++ (S1_504050100_1 ++ (S1_504050100_2))) 300 U1_504050100 682 14856 50 = true := by decide +kernel
theorem tf1_504050100 : (S1_504050100_0 ++ (S1_504050100_1 ++ (S1_504050100_2))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

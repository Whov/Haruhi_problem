import Cases.N1_504050502
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504050502_4025 : gapC PR1_504050502 3055 2267 U1_504050502 4025 1256 = true := by decide +kernel
theorem tr1_504050502 : topR 451 2064 PR1_504050502 3055 2267 (S1_504050502_0 ++ (S1_504050502_1 ++ (S1_504050502_2 ++ (S1_504050502_3 ++ (S1_504050502_4))))) 300 U1_504050502 682 6571 2416 = true := by decide +kernel
theorem tf1_504050502 : (S1_504050502_0 ++ (S1_504050502_1 ++ (S1_504050502_2 ++ (S1_504050502_3 ++ (S1_504050502_4))))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

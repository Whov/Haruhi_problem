import Cases.N1_21
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_21_2173 : gapC PR1_21 3195 2824 U1_21 2173 654 = true := by decide +kernel
theorem tr1_21 : topR 451 2064 PR1_21 3195 2824 (S1_21_0 ++ (S1_21_1)) 300 U1_21 1090 12935 694 = true := by decide +kernel
theorem tf1_21 : (S1_21_0 ++ (S1_21_1)).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

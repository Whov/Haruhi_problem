import Cases.N1_5040102010101
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_5040102010101_3025 : gapC PR1_5040102010101 3300 2347 U1_5040102010101 3025 2006 = true := by decide +kernel
theorem r1_5040102010101_1 : S1_5040102010101_1.all (fun s => rightC 451 2064 PR1_5040102010101 3300 2347 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem tr1_5040102010101 : topR 451 2064 PR1_5040102010101 3300 2347 (S1_5040102010101_0 ++ (S1_5040102010101_1)) 300 U1_5040102010101 478 17529 3689 = true := by decide +kernel
theorem tf1_5040102010101 : (S1_5040102010101_0 ++ (S1_5040102010101_1)).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

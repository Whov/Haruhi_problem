import Cases.N1_5040102020103
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_5040102020103_1263 : gapC PR1_5040102020103 3230 2404 U1_5040102020103 1263 1732 = true := by decide +kernel
theorem tr1_5040102020103 : topR 451 2064 PR1_5040102020103 3230 2404 (S1_5040102020103_0 ++ (S1_5040102020103_1 ++ (S1_5040102020103_2))) 300 U1_5040102020103 1380 15186 304 = true := by decide +kernel
theorem tf1_5040102020103 : (S1_5040102020103_0 ++ (S1_5040102020103_1 ++ (S1_5040102020103_2))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

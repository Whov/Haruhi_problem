import Cases.N1_5040102020102
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem r1_5040102020102_1 : S1_5040102020102_1.all (fun s => rightC 451 2064 PR1_5040102020102 3945 3189 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem r1_5040102020102_2 : S1_5040102020102_2.all (fun s => rightC 451 2064 PR1_5040102020102 3945 3189 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem tr1_5040102020102 : topR 451 2064 PR1_5040102020102 3945 3189 (S1_5040102020102_0 ++ (S1_5040102020102_1 ++ (S1_5040102020102_2 ++ (S1_5040102020102_3 ++ (S1_5040102020102_4 ++ (S1_5040102020102_5)))))) 300 U1_5040102020102 478 105491 302 = true := by decide +kernel
theorem tf1_5040102020102 : (S1_5040102020102_0 ++ (S1_5040102020102_1 ++ (S1_5040102020102_2 ++ (S1_5040102020102_3 ++ (S1_5040102020102_4 ++ (S1_5040102020102_5)))))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

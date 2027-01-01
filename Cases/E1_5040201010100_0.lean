import Cases.N1_5040201010100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_5040201010100_0 : gapC PR1_5040201010100 3945 2935 U1_5040201010100 0 3959 = true := by decide +kernel
theorem tr1_5040201010100 : topR 451 2064 PR1_5040201010100 3945 2935 (S1_5040201010100_0 ++ (S1_5040201010100_1)) 300 U1_5040201010100 27 103937 2890 = true := by decide +kernel
theorem tf1_5040201010100 : (S1_5040201010100_0 ++ (S1_5040201010100_1)).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
theorem r1_5040201010100_1 : S1_5040201010100_1.all (fun s => rightC 451 2064 PR1_5040201010100 3945 2935 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
end K8

import Cases.N1_14
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_14_1688 : gapC PR1_14 3440 3248 U1_14 1688 503 = true := by decide +kernel
theorem tr1_14 : topR 451 2064 PR1_14 3440 3248 (S1_14_0 ++ (S1_14_1 ++ (S1_14_2))) 300 U1_14 1090 24769 1969 = true := by decide +kernel
theorem tf1_14 : (S1_14_0 ++ (S1_14_1 ++ (S1_14_2))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
theorem g1_14_150_6_4 : gapP PR1_14 3440 3248 U1_14 150 6 [34, 34, 34, 34] 64424509439 = true := by decide +kernel
theorem g1_14_150 : gapR PR1_14 3440 3248 U1_14 150 63 = true := by decide +kernel
theorem g1_14_150_6_5 : gapP PR1_14 3440 3248 U1_14 150 6 [34, 34, 34, 34, 32] 51539607551 = true := by decide +kernel
theorem g1_14_150_6_6 : gapP PR1_14 3440 3248 U1_14 150 6 [34, 34, 34, 34, 32, 34] 51539607551 = true := by decide +kernel
theorem g1_14_150_6_2 : gapP PR1_14 3440 3248 U1_14 150 6 [34, 34] 51539607551 = true := by decide +kernel
theorem g1_14_150_6_1 : gapP PR1_14 3440 3248 U1_14 150 6 [34] 51539607551 = true := by decide +kernel
theorem g1_14_150_6_0 : gapP PR1_14 3440 3248 U1_14 150 6 [] 51539607551 = true := by decide +kernel
end K8

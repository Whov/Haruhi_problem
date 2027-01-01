import Cases.N1_402010200
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_402010200_1203 : gapC PR1_402010200 3230 2464 U1_402010200 1203 1094 = true := by decide +kernel
theorem tr1_402010200 : topR 451 2064 PR1_402010200 3230 2464 (S1_402010200_0 ++ (S1_402010200_1 ++ (S1_402010200_2 ++ (S1_402010200_3 ++ (S1_402010200_4))))) 300 U1_402010200 682 15193 150 = true := by decide +kernel
theorem tf1_402010200 : (S1_402010200_0 ++ (S1_402010200_1 ++ (S1_402010200_2 ++ (S1_402010200_3 ++ (S1_402010200_4))))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

import Cases.N1_50405030302
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_50405030302_4874 : gapC PR1_50405030302 3055 2358 U1_50405030302 4874 886 = true := by decide +kernel
theorem r1_50405030302_0 : S1_50405030302_0.all (fun s => rightC 451 2064 PR1_50405030302 3055 2358 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem tr1_50405030302 : topR 451 2064 PR1_50405030302 3055 2358 (S1_50405030302_0 ++ (S1_50405030302_1 ++ (S1_50405030302_2 ++ (S1_50405030302_3 ++ (S1_50405030302_4))))) 300 U1_50405030302 580 6620 3574 = true := by decide +kernel
theorem tf1_50405030302 : (S1_50405030302_0 ++ (S1_50405030302_1 ++ (S1_50405030302_2 ++ (S1_50405030302_3 ++ (S1_50405030302_4))))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

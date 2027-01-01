import Cases.N1_504050102
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504050102_289 : gapC PR1_504050102 3230 2419 U1_504050102 289 254 = true := by decide +kernel
theorem tr1_504050102 : topR 451 2064 PR1_504050102 3230 2419 (S1_504050102_0 ++ (S1_504050102_1 ++ (S1_504050102_2 ++ (S1_504050102_3 ++ (S1_504050102_4 ++ (S1_504050102_5 ++ (S1_504050102_6))))))) 300 U1_504050102 682 14939 3142 = true := by decide +kernel
theorem tf1_504050102 : (S1_504050102_0 ++ (S1_504050102_1 ++ (S1_504050102_2 ++ (S1_504050102_3 ++ (S1_504050102_4 ++ (S1_504050102_5 ++ (S1_504050102_6))))))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

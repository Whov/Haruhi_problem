import Cases.N1_50403020100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_50403020100_660 : gapC PR1_50403020100 3910 3623 U1_50403020100 660 2239 = true := by decide +kernel
theorem tr1_50403020100 : topR 451 2064 PR1_50403020100 3910 3623 (S1_50403020100_0 ++ (S1_50403020100_1 ++ (S1_50403020100_2 ++ (S1_50403020100_3)))) 300 U1_50403020100 580 129714 4228 = true := by decide +kernel
theorem tf1_50403020100 : (S1_50403020100_0 ++ (S1_50403020100_1 ++ (S1_50403020100_2 ++ (S1_50403020100_3)))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

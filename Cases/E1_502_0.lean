import Cases.N1_502
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_502_415 : gapC PR1_502 4000 3044 U1_502 415 607 = true := by decide +kernel
theorem tr1_502 : topR 451 2064 PR1_502 4000 3044 (S1_502_0 ++ (S1_502_1 ++ (S1_502_2))) 300 U1_502 537 51688 1727 = true := by decide +kernel
theorem tf1_502 : (S1_502_0 ++ (S1_502_1 ++ (S1_502_2))).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
theorem g1_502_5526 : gapC PR1_502 4000 3044 U1_502 5526 234 = true := by decide +kernel
end K8

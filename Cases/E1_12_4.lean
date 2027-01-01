import Cases.N1_12
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_12_1789 : gapC PR1_12 3307 2583 U1_12 1789 480 = true := by decide +kernel
theorem tr1_12 : topR 451 2064 PR1_12 3307 2583 (S1_12_0 ++ (S1_12_1)) 300 U1_12 1090 17910 1024 = true := by decide +kernel
theorem tf1_12 : (S1_12_0 ++ (S1_12_1)).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

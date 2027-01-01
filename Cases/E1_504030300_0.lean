import Cases.N1_504030300
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_504030300_1482 : gapC PR1_504030300 3910 3089 U1_504030300 1482 2633 = true := by decide +kernel
theorem h1_504030300 : headC INV 769 451 1 true p1_504030300 PR1_504030300 3910 3089 2401 U1_504030300 231 3689 2708070 128261 = true := by decide +kernel
theorem r1_504030300_1 : S1_504030300_1.all (fun s => rightC 451 2064 PR1_504030300 3910 3089 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem tr1_504030300 : topR 451 2064 PR1_504030300 3910 3089 (S1_504030300_0 ++ (S1_504030300_1)) 300 U1_504030300 231 128261 3689 = true := by decide +kernel
theorem tf1_504030300 : (S1_504030300_0 ++ (S1_504030300_1)).all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true := by decide +kernel
end K8

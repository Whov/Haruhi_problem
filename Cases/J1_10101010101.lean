import Cases.Tgt
import Cases.E1_10101010101_0
import Cases.E1_10101010101_1
import Cases.E1_10101010101_2
import Cases.E1_10101010101_3
import Cases.E1_10101010101_4
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_10101010101 : Head 769 451 1 true p1_10101010101 PR1_10101010101 3230 2415 1321 U1_10101010101 580 2338 2314760 14577 := head_ok invOK h1_10101010101
theorem G1_10101010101 : ∀ r < 5760, RingOK PR1_10101010101 3230 2415 U1_10101010101 r := rings_all (rings_cat (Hd1_10101010101.rows (lo := 0) (n := 323) (by decide) g1_10101010101_0) (rings_cat (Hd1_10101010101.rows (lo := 323) (n := 391) (by decide) g1_10101010101_323) (rings_cat (Hd1_10101010101.rows (lo := 714) (n := 1618) (by decide) g1_10101010101_714) (rings_cat (Hd1_10101010101.rows (lo := 2332) (n := 1683) (by decide) g1_10101010101_2332) (rings_cat (Hd1_10101010101.rows (lo := 4015) (n := 1543) (by decide) g1_10101010101_4015) (Hd1_10101010101.rows (lo := 5558) (n := 202) (by decide) g1_10101010101_5558))))))
theorem d1_10101010101 : Dead 769 451 (fun k => 1 ≤ k) p1_10101010101 := dead_of (by decide) (closed_of Hd1_10101010101 G1_10101010101 (Hd1_10101010101.split tr1_10101010101 tf1_10101010101 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_10101010101_0) (fa_cat (List.all_eq_true.mp r1_10101010101_1) (fa_cat (List.all_eq_true.mp r1_10101010101_2) (List.all_eq_true.mp r1_10101010101_3)))))) _ (fun k h => h) hT1
end K8

import Cases.Tgt
import Cases.E1_10101010100_0
import Cases.E1_10101010100_1
import Cases.E1_10101010100_2
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_10101010100 : Head 769 451 1 true p1_10101010100 PR1_10101010100 3650 2791 1861 U1_10101010100 580 680 2598200 34453 := head_ok invOK h1_10101010100
theorem G1_10101010100 : ∀ r < 5760, RingOK PR1_10101010100 3650 2791 U1_10101010100 r := rings_all (rings_cat (Hd1_10101010100.rows (lo := 0) (n := 565) (by decide) g1_10101010100_0) (rings_cat (Hd1_10101010100.rows (lo := 565) (n := 1925) (by decide) g1_10101010100_565) (rings_cat (Hd1_10101010100.rows (lo := 2490) (n := 2353) (by decide) g1_10101010100_2490) (Hd1_10101010100.rows (lo := 4843) (n := 917) (by decide) g1_10101010100_4843))))
theorem d1_10101010100 : Dead 769 451 (fun k => 1 ≤ k) p1_10101010100 := dead_of (by decide) (closed_of Hd1_10101010100 G1_10101010100 (Hd1_10101010100.split tr1_10101010100 tf1_10101010100 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_10101010100_0) (List.all_eq_true.mp r1_10101010100_1)))) _ (fun k h => h) hT1
end K8

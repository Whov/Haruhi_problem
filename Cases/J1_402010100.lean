import Cases.Tgt
import Cases.E1_402010100_0
import Cases.E1_402010100_1
import Cases.E1_402010100_2
import Cases.E1_402010100_3
import Cases.E1_402010100_4
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_402010100 : Head 769 451 1 true p1_402010100 PR1_402010100 3405 2473 1543 U1_402010100 682 3719 2446250 22987 := head_ok invOK h1_402010100
theorem G1_402010100 : ∀ r < 5760, RingOK PR1_402010100 3405 2473 U1_402010100 r := rings_all (rings_cat (Hd1_402010100.rows (lo := 0) (n := 377) (by decide) g1_402010100_0) (rings_cat (Hd1_402010100.rows (lo := 377) (n := 362) (by decide) g1_402010100_377) (rings_cat (Hd1_402010100.rows (lo := 739) (n := 1416) (by decide) g1_402010100_739) (rings_cat (Hd1_402010100.rows (lo := 2155) (n := 1796) (by decide) g1_402010100_2155) (rings_cat (Hd1_402010100.rows (lo := 3951) (n := 1618) (by decide) g1_402010100_3951) (Hd1_402010100.rows (lo := 5569) (n := 191) (by decide) g1_402010100_5569))))))
theorem d1_402010100 : Dead 769 451 (fun k => 1 ≤ k) p1_402010100 := dead_of (by decide) (closed_of Hd1_402010100 G1_402010100 (Hd1_402010100.split tr1_402010100 tf1_402010100 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_402010100_0) (List.all_eq_true.mp r1_402010100_1)))) _ (fun k h => h) hT1
end K8

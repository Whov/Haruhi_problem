import Cases.Tgt
import Cases.E1_504030100_0
import Cases.E1_504030100_1
import Cases.E1_504030100_2
import Cases.E1_504030100_3
import Cases.E1_504030100_4
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_504030100 : Head 769 451 1 true p1_504030100 PR1_504030100 3650 2616 1816 U1_504030100 682 2185 2612500 34533 := head_ok invOK h1_504030100
theorem G1_504030100 : ∀ r < 5760, RingOK PR1_504030100 3650 2616 U1_504030100 r := rings_all (rings_cat (Hd1_504030100.rows (lo := 0) (n := 372) (by decide) g1_504030100_0) (rings_cat (Hd1_504030100.rows (lo := 372) (n := 488) (by decide) g1_504030100_372) (rings_cat (Hd1_504030100.rows (lo := 860) (n := 1614) (by decide) g1_504030100_860) (rings_cat (Hd1_504030100.rows (lo := 2474) (n := 1642) (by decide) g1_504030100_2474) (Hd1_504030100.rows (lo := 4116) (n := 1644) (by decide) g1_504030100_4116)))))
theorem d1_504030100 : Dead 769 451 (fun k => 1 ≤ k) p1_504030100 := dead_of (by decide) (closed_of Hd1_504030100 G1_504030100 (Hd1_504030100.split tr1_504030100 tf1_504030100 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_504030100_0) (fa_cat (List.all_eq_true.mp r1_504030100_1) (List.all_eq_true.mp r1_504030100_2))))) _ (fun k h => h) hT1
end K8

import Cases.Tgt
import Cases.E1_504050503_0
import Cases.E1_504050503_1
import Cases.E1_504050503_2
import Cases.E1_504050503_3
import Cases.E1_504050503_4
import Cases.E1_504050503_5
import Cases.E1_504050503_6
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_504050503 : Head 769 451 1 true p1_504050503 PR1_504050503 3055 2129 781 U1_504050503 1584 2418 2207820 6911 := head_ok invOK h1_504050503
theorem G1_504050503 : ∀ r < 5760, RingOK PR1_504050503 3055 2129 U1_504050503 r := rings_all (rings_cat (Hd1_504050503.rows (lo := 0) (n := 313) (by decide) g1_504050503_0) (rings_cat (Hd1_504050503.rows (lo := 313) (n := 260) (by decide) g1_504050503_313) (rings_cat (Hd1_504050503.rows (lo := 573) (n := 716) (by decide) g1_504050503_573) (rings_cat (Hd1_504050503.rows (lo := 1289) (n := 1068) (by decide) g1_504050503_1289) (rings_cat (Hd1_504050503.rows (lo := 2357) (n := 1333) (by decide) g1_504050503_2357) (rings_cat (Hd1_504050503.rows (lo := 3690) (n := 1292) (by decide) g1_504050503_3690) (Hd1_504050503.rows (lo := 4982) (n := 778) (by decide) g1_504050503_4982)))))))
theorem d1_504050503 : Dead 769 451 (fun k => 1 ≤ k) p1_504050503 := dead_of (by decide) (closed_of Hd1_504050503 G1_504050503 (Hd1_504050503.split tr1_504050503 tf1_504050503 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_504050503_0) (fa_cat (List.all_eq_true.mp r1_504050503_1) (fa_cat (List.all_eq_true.mp r1_504050503_2) (List.all_eq_true.mp r1_504050503_3)))))) _ (fun k h => h) hT1
end K8

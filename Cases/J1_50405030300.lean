import Cases.Tgt
import Cases.E1_50405030300_0
import Cases.E1_50405030300_1
import Cases.E1_50405030300_2
import Cases.E1_50405030300_3
import Cases.E1_50405030300_4
import Cases.E1_50405030300_5
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_50405030300 : Head 769 451 1 true p1_50405030300 PR1_50405030300 3880 2799 1166 U1_50405030300 580 1036 2645440 152126 := head_ok invOK h1_50405030300
theorem G1_50405030300 : ∀ r < 5760, RingOK PR1_50405030300 3880 2799 U1_50405030300 r := rings_all (rings_cat (Hd1_50405030300.rows (lo := 0) (n := 1548) (by decide) g1_50405030300_0) (Hd1_50405030300.rows (lo := 1548) (n := 4212) (by decide) g1_50405030300_1548))
theorem d1_50405030300 : Dead 769 451 (fun k => 1 ≤ k) p1_50405030300 := dead_of (by decide) (closed_of Hd1_50405030300 G1_50405030300 (Hd1_50405030300.split tr1_50405030300 tf1_50405030300 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_50405030300_0) (fa_cat (List.all_eq_true.mp r1_50405030300_1) (fa_cat (List.all_eq_true.mp r1_50405030300_2) (fa_cat (List.all_eq_true.mp r1_50405030300_3) (fa_cat (List.all_eq_true.mp r1_50405030300_4) (fa_cat (List.all_eq_true.mp r1_50405030300_5) (fa_cat (List.all_eq_true.mp r1_50405030300_6) (fa_cat (List.all_eq_true.mp r1_50405030300_7) (List.all_eq_true.mp r1_50405030300_8))))))))))) _ (fun k h => h) hT1
end K8

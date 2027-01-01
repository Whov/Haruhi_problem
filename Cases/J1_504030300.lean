import Cases.Tgt
import Cases.E1_504030300_0
import Cases.E1_504030300_1
import Cases.E1_504030300_2
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_504030300 : Head 769 451 1 true p1_504030300 PR1_504030300 3910 3089 2401 U1_504030300 231 3689 2708070 128261 := head_ok invOK h1_504030300
theorem G1_504030300 : ∀ r < 5760, RingOK PR1_504030300 3910 3089 U1_504030300 r := rings_all (rings_cat (Hd1_504030300.rows (lo := 0) (n := 411) (by decide) g1_504030300_0) (rings_cat (Hd1_504030300.rows (lo := 411) (n := 1071) (by decide) g1_504030300_411) (rings_cat (Hd1_504030300.rows (lo := 1482) (n := 2633) (by decide) g1_504030300_1482) (Hd1_504030300.rows (lo := 4115) (n := 1645) (by decide) g1_504030300_4115))))
theorem d1_504030300 : Dead 769 451 (fun k => 1 ≤ k) p1_504030300 := dead_of (by decide) (closed_of Hd1_504030300 G1_504030300 (Hd1_504030300.split tr1_504030300 tf1_504030300 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_504030300_0) (List.all_eq_true.mp r1_504030300_1)))) _ (fun k h => h) hT1
end K8

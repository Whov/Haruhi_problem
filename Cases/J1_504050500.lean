import Cases.Tgt
import Cases.E1_504050500_0
import Cases.E1_504050500_1
import Cases.E1_504050500_2
import Cases.E1_504050500_3
import Cases.E1_504050500_4
import Cases.E1_504050500_5
import Cases.E1_504050500_6
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_504050500 : Head 769 451 1 true p1_504050500 PR1_504050500 3230 2322 1166 U1_504050500 682 2458 2327500 14509 := head_ok invOK h1_504050500
theorem G1_504050500 : ∀ r < 5760, RingOK PR1_504050500 3230 2322 U1_504050500 r := rings_all (rings_cat (Hd1_504050500.rows (lo := 0) (n := 319) (by decide) g1_504050500_0) (rings_cat (Hd1_504050500.rows (lo := 319) (n := 261) (by decide) g1_504050500_319) (rings_cat (Hd1_504050500.rows (lo := 580) (n := 841) (by decide) g1_504050500_580) (rings_cat (Hd1_504050500.rows (lo := 1421) (n := 1369) (by decide) g1_504050500_1421) (rings_cat (Hd1_504050500.rows (lo := 2790) (n := 1178) (by decide) g1_504050500_2790) (rings_cat (Hd1_504050500.rows (lo := 3968) (n := 1373) (by decide) g1_504050500_3968) (Hd1_504050500.rows (lo := 5341) (n := 419) (by decide) g1_504050500_5341)))))))
theorem d1_504050500 : Dead 769 451 (fun k => 1 ≤ k) p1_504050500 := dead_of (by decide) (closed_of Hd1_504050500 G1_504050500 (Hd1_504050500.split tr1_504050500 tf1_504050500 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_504050500_0) (fa_cat (List.all_eq_true.mp r1_504050500_1) (fa_cat (List.all_eq_true.mp r1_504050500_2) (fa_cat (List.all_eq_true.mp r1_504050500_3) (fa_cat (List.all_eq_true.mp r1_504050500_4) (List.all_eq_true.mp r1_504050500_5)))))))) _ (fun k h => h) hT1
end K8

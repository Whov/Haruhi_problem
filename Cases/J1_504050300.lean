import Cases.Tgt
import Cases.E1_504050300_0
import Cases.E1_504050300_1
import Cases.E1_504050300_2
import Cases.E1_504050300_3
import Cases.E1_504050300_4
import Cases.E1_504050300_5
import Cases.E1_504050300_6
import Cases.E1_504050300_7
import Cases.E1_504050300_8
import Cases.E1_504050300_9
import Cases.E1_504050300_10
import Cases.E1_504050300_11
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_504050300 : Head 769 451 1 true p1_504050300 PR1_504050300 3405 2924 1699 U1_504050300 682 3438 2446250 23594 := head_ok invOK h1_504050300
theorem G1_504050300 : ∀ r < 5760, RingOK PR1_504050300 3405 2924 U1_504050300 r := rings_all (rings_cat (Hd1_504050300.rows (lo := 0) (n := 259) (by decide) g1_504050300_0) (rings_cat (Hd1_504050300.rows (lo := 259) (n := 264) (by decide) g1_504050300_259) (rings_cat (Hd1_504050300.rows (lo := 523) (n := 695) (by decide) g1_504050300_523) (rings_cat (Hd1_504050300.rows (lo := 1218) (n := 1639) (by decide) g1_504050300_1218) (rings_cat (Hd1_504050300.rows (lo := 2857) (n := 1393) (by decide) g1_504050300_2857) (Hd1_504050300.rows (lo := 4250) (n := 1510) (by decide) g1_504050300_4250))))))
theorem d1_504050300 : Dead 769 451 (fun k => 1 ≤ k) p1_504050300 := dead_of (by decide) (closed_of Hd1_504050300 G1_504050300 (Hd1_504050300.split tr1_504050300 tf1_504050300 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_504050300_0) (fa_cat (List.all_eq_true.mp r1_504050300_1) (fa_cat (List.all_eq_true.mp r1_504050300_2) (fa_cat (List.all_eq_true.mp r1_504050300_3) (fa_cat (List.all_eq_true.mp r1_504050300_4) (fa_cat (List.all_eq_true.mp r1_504050300_5) (fa_cat (List.all_eq_true.mp r1_504050300_6) (fa_cat (List.all_eq_true.mp r1_504050300_7) (fa_cat (List.all_eq_true.mp r1_504050300_8) (fa_cat (List.all_eq_true.mp r1_504050300_9) (fa_cat (List.all_eq_true.mp r1_504050300_10) (fa_cat (List.all_eq_true.mp r1_504050300_11) (fa_cat (List.all_eq_true.mp r1_504050300_12) (fa_cat (List.all_eq_true.mp r1_504050300_13) (fa_cat (List.all_eq_true.mp r1_504050300_14) (fa_cat (List.all_eq_true.mp r1_504050300_15) (List.all_eq_true.mp r1_504050300_16))))))))))))))))))) _ (fun k h => h) hT1
end K8

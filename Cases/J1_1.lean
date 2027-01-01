import Cases.Tgt
import Cases.E1_1_0
import Cases.E1_1_1
import Cases.E1_1_2
import Cases.E1_1_3
import Cases.E1_1_4
import Cases.E1_1_5
import Cases.E1_1_6
import Cases.E1_1_7
import Cases.E1_1_8
import Cases.E1_1_9
import Cases.E1_1_10
import Cases.E1_1_11
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_1 : Head 769 451 1 true p1_1 PR1_1 4035 3128 2281 U1_1 188 3368 2937880 53430 := head_ok invOK h1_1
theorem G1_1 : ∀ r < 5760, RingOK PR1_1 4035 3128 U1_1 r := rings_all (rings_cat (Hd1_1.rows (lo := 0) (n := 564) (by decide) g1_1_0) (rings_cat (Hd1_1.rows (lo := 564) (n := 1415) (by decide) g1_1_564) (rings_cat (Hd1_1.rows (lo := 1979) (n := 1765) (by decide) g1_1_1979) (rings_cat (Hd1_1.rows (lo := 3744) (n := 1702) (by decide) g1_1_3744) (Hd1_1.rows (lo := 5446) (n := 314) (by decide) g1_1_5446)))))
theorem d1_1 : Dead 769 451 (fun k => 1 ≤ k) p1_1 := dead_of (by decide) (closed_of Hd1_1 G1_1 (Hd1_1.split tr1_1 tf1_1 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_1_0) (fa_cat (List.all_eq_true.mp r1_1_1) (fa_cat (List.all_eq_true.mp r1_1_2) (fa_cat (List.all_eq_true.mp r1_1_3) (fa_cat (List.all_eq_true.mp r1_1_4) (fa_cat (List.all_eq_true.mp r1_1_5) (fa_cat (List.all_eq_true.mp r1_1_6) (fa_cat (List.all_eq_true.mp r1_1_7) (fa_cat (List.all_eq_true.mp r1_1_8) (fa_cat (List.all_eq_true.mp r1_1_9) (fa_cat (List.all_eq_true.mp r1_1_10) (fa_cat (List.all_eq_true.mp r1_1_11) (fa_cat (List.all_eq_true.mp r1_1_12) (fa_cat (List.all_eq_true.mp r1_1_13) (fa_cat (List.all_eq_true.mp r1_1_14) (fa_cat (List.all_eq_true.mp r1_1_15) (fa_cat (List.all_eq_true.mp r1_1_16) (fa_cat (List.all_eq_true.mp r1_1_17) (fa_cat (List.all_eq_true.mp r1_1_18) (fa_cat (List.all_eq_true.mp r1_1_19) (fa_cat (List.all_eq_true.mp r1_1_20) (List.all_eq_true.mp r1_1_21)))))))))))))))))))))))) _ (fun k h => h) hT1
end K8

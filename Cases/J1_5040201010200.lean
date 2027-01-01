import Cases.Tgt
import Cases.E1_5040201010200_0
import Cases.E1_5040201010200_1
import Cases.E1_5040201010200_2
import Cases.E1_5040201010200_3
import Cases.E1_5040201010200_4
import Cases.E1_5040201010200_5
import Cases.E1_5040201010200_6
import Cases.E1_5040201010200_7
import Cases.E1_5040201010200_8
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_5040201010200 : Head 769 451 1 true p1_5040201010200 PR1_5040201010200 3910 2789 2161 U1_5040201010200 929 4608 2677290 127221 := head_ok invOK h1_5040201010200
theorem G1_5040201010200 : ∀ r < 5760, RingOK PR1_5040201010200 3910 2789 U1_5040201010200 r := rings_all (rings_cat (Hd1_5040201010200.rows (lo := 0) (n := 2988) (by decide) g1_5040201010200_0) (Hd1_5040201010200.rows (lo := 2988) (n := 2772) (by decide) g1_5040201010200_2988))
theorem d1_5040201010200 : Dead 769 451 (fun k => 1 ≤ k) p1_5040201010200 := dead_of (by decide) (closed_of Hd1_5040201010200 G1_5040201010200 (Hd1_5040201010200.split tr1_5040201010200 tf1_5040201010200 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_5040201010200_0) (fa_cat (List.all_eq_true.mp r1_5040201010200_1) (fa_cat (List.all_eq_true.mp r1_5040201010200_2) (fa_cat (List.all_eq_true.mp r1_5040201010200_3) (fa_cat (List.all_eq_true.mp r1_5040201010200_4) (fa_cat (List.all_eq_true.mp r1_5040201010200_5) (fa_cat (List.all_eq_true.mp r1_5040201010200_6) (fa_cat (List.all_eq_true.mp r1_5040201010200_7) (fa_cat (List.all_eq_true.mp r1_5040201010200_8) (fa_cat (List.all_eq_true.mp r1_5040201010200_9) (fa_cat (List.all_eq_true.mp r1_5040201010200_10) (fa_cat (List.all_eq_true.mp r1_5040201010200_11) (fa_cat (List.all_eq_true.mp r1_5040201010200_12) (fa_cat (List.all_eq_true.mp r1_5040201010200_13) (fa_cat (List.all_eq_true.mp r1_5040201010200_14) (fa_cat (List.all_eq_true.mp r1_5040201010200_15) (fa_cat (List.all_eq_true.mp r1_5040201010200_16) (List.all_eq_true.mp r1_5040201010200_17)))))))))))))))))))) _ (fun k h => h) hT1
end K8

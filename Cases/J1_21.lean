import Cases.Tgt
import Cases.E1_21_0
import Cases.E1_21_1
import Cases.E1_21_2
import Cases.E1_21_3
import Cases.E1_21_4
import Cases.E1_21_5
import Cases.E1_21_6
import Cases.E1_21_7
import Cases.E1_21_8
import Cases.E1_21_9
import Cases.E1_21_10
import Cases.E1_21_11
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_21 : Head 769 451 1 true p1_21 PR1_21 3195 2824 0 U1_21 1090 694 2354190 12935 := head_ok invOK h1_21
theorem G1_21 : ∀ r < 5760, RingOK PR1_21 3195 2824 U1_21 r := rings_all (rings_cat (Hd1_21.rows (lo := 0) (n := 104) (by decide) g1_21_0) (rings_cat (Hd1_21.rows (lo := 104) (n := 141) (by decide) g1_21_104) (rings_cat (Hd1_21.rows (lo := 245) (n := 140) (by decide) g1_21_245) (rings_cat (Hd1_21.rows (lo := 385) (n := 118) (by decide) g1_21_385) (rings_cat (Hd1_21.rows (lo := 503) (n := 117) (by decide) g1_21_503) (rings_cat (Hd1_21.rows (lo := 620) (n := 76) (by decide) g1_21_620) (rings_cat (Hd1_21.rows (lo := 696) (n := 472) (by decide) g1_21_696) (rings_cat (Hd1_21.rows (lo := 1168) (n := 543) (by decide) g1_21_1168) (rings_cat (Hd1_21.rows (lo := 1711) (n := 462) (by decide) g1_21_1711) (rings_cat (Hd1_21.rows (lo := 2173) (n := 654) (by decide) g1_21_2173) (rings_cat (Hd1_21.rows (lo := 2827) (n := 653) (by decide) g1_21_2827) (rings_cat (Hd1_21.rows (lo := 3480) (n := 462) (by decide) g1_21_3480) (rings_cat (Hd1_21.rows (lo := 3942) (n := 614) (by decide) g1_21_3942) (rings_cat (Hd1_21.rows (lo := 4556) (n := 560) (by decide) g1_21_4556) (rings_cat (Hd1_21.rows (lo := 5116) (n := 520) (by decide) g1_21_5116) (Hd1_21.rows (lo := 5636) (n := 124) (by decide) g1_21_5636))))))))))))))))
theorem d1_21 : Dead 769 451 (fun k => 1 ≤ k) p1_21 := dead_of (by decide) (closed_of Hd1_21 G1_21 (Hd1_21.split tr1_21 tf1_21 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_21_0) (List.all_eq_true.mp r1_21_1)))) _ (fun k h => h) hT1
end K8

import Cases.Tgt
import Cases.E1_18_0
import Cases.E1_18_1
import Cases.E1_18_2
import Cases.E1_18_3
import Cases.E1_18_4
import Cases.E1_18_5
import Cases.E1_18_6
import Cases.E1_18_7
import Cases.E1_18_8
import Cases.E1_18_9
import Cases.E1_18_10
import Cases.E1_18_11
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_18 : Head 769 451 1 true p1_18 PR1_18 3440 2755 0 U1_18 1090 1436 2524080 24276 := head_ok invOK h1_18
theorem G1_18 : ∀ r < 5760, RingOK PR1_18 3440 2755 U1_18 r := rings_all (rings_cat (Hd1_18.rows (lo := 0) (n := 112) (by decide) g1_18_0) (rings_cat (Hd1_18.rows (lo := 112) (n := 99) (by decide) g1_18_112) (rings_cat (Hd1_18.rows (lo := 211) (n := 118) (by decide) g1_18_211) (rings_cat (Hd1_18.rows (lo := 329) (n := 128) (by decide) g1_18_329) (rings_cat (Hd1_18.rows (lo := 457) (n := 58) (by decide) g1_18_457) (rings_cat (Hd1_18.rows (lo := 515) (n := 108) (by decide) g1_18_515) (rings_cat (Hd1_18.rows (lo := 623) (n := 80) (by decide) g1_18_623) (rings_cat (Hd1_18.rows (lo := 703) (n := 428) (by decide) g1_18_703) (rings_cat (Hd1_18.rows (lo := 1131) (n := 538) (by decide) g1_18_1131) (rings_cat (Hd1_18.rows (lo := 1669) (n := 569) (by decide) g1_18_1669) (rings_cat (Hd1_18.rows (lo := 2238) (n := 741) (by decide) g1_18_2238) (rings_cat (Hd1_18.rows (lo := 2979) (n := 564) (by decide) g1_18_2979) (rings_cat (Hd1_18.rows (lo := 3543) (n := 602) (by decide) g1_18_3543) (rings_cat (Hd1_18.rows (lo := 4145) (n := 640) (by decide) g1_18_4145) (rings_cat (Hd1_18.rows (lo := 4785) (n := 588) (by decide) g1_18_4785) (Hd1_18.rows (lo := 5373) (n := 387) (by decide) g1_18_5373))))))))))))))))
theorem d1_18 : Dead 769 451 (fun k => 1 ≤ k) p1_18 := dead_of (by decide) (closed_of Hd1_18 G1_18 (Hd1_18.split tr1_18 tf1_18 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_18_0) (List.all_eq_true.mp r1_18_1)))) _ (fun k h => h) hT1
end K8

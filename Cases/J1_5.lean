import Cases.Tgt
import Cases.E1_5_0
import Cases.E1_5_1
import Cases.E1_5_2
import Cases.E1_5_3
import Cases.E1_5_4
import Cases.E1_5_5
import Cases.E1_5_6
import Cases.E1_5_7
import Cases.E1_5_8
import Cases.E1_5_9
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_5 : Head 769 451 1 true p1_5 PR1_5 3300 2593 0 U1_5 1090 422 2427000 17594 := head_ok invOK h1_5
theorem G1_5 : ∀ r < 5760, RingOK PR1_5 3300 2593 U1_5 r := rings_all (rings_cat (Hd1_5.rows (lo := 0) (n := 129) (by decide) g1_5_0) (rings_cat (Hd1_5.rows (lo := 129) (n := 112) (by decide) g1_5_129) (rings_cat (Hd1_5.rows (lo := 241) (n := 107) (by decide) g1_5_241) (rings_cat (Hd1_5.rows (lo := 348) (n := 146) (by decide) g1_5_348) (rings_cat (Hd1_5.rows (lo := 494) (n := 149) (by decide) g1_5_494) (rings_cat (Hd1_5.rows (lo := 643) (n := 343) (by decide) g1_5_643) (rings_cat (Hd1_5.rows (lo := 986) (n := 656) (by decide) g1_5_986) (rings_cat (Hd1_5.rows (lo := 1642) (n := 578) (by decide) g1_5_1642) (rings_cat (Hd1_5.rows (lo := 2220) (n := 653) (by decide) g1_5_2220) (rings_cat (Hd1_5.rows (lo := 2873) (n := 679) (by decide) g1_5_2873) (rings_cat (Hd1_5.rows (lo := 3552) (n := 580) (by decide) g1_5_3552) (rings_cat (Hd1_5.rows (lo := 4132) (n := 684) (by decide) g1_5_4132) (rings_cat (Hd1_5.rows (lo := 4816) (n := 732) (by decide) g1_5_4816) (Hd1_5.rows (lo := 5548) (n := 212) (by decide) g1_5_5548))))))))))))))
theorem d1_5 : Dead 769 451 (fun k => 1 ≤ k) p1_5 := dead_of (by decide) (closed_of Hd1_5 G1_5 (Hd1_5.split tr1_5 tf1_5 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_5_0) (List.all_eq_true.mp r1_5_1)))) _ (fun k h => h) hT1
end K8

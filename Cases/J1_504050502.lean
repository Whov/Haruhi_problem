import Cases.Tgt
import Cases.E1_504050502_0
import Cases.E1_504050502_1
import Cases.E1_504050502_2
import Cases.E1_504050502_3
import Cases.E1_504050502_4
import Cases.E1_504050502_5
import Cases.E1_504050502_6
import Cases.E1_504050502_7
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_504050502 : Head 769 451 1 true p1_504050502 PR1_504050502 3055 2267 1233 U1_504050502 682 2416 2208750 6571 := head_ok invOK h1_504050502
theorem G1_504050502 : ∀ r < 5760, RingOK PR1_504050502 3055 2267 U1_504050502 r := rings_all (rings_cat (Hd1_504050502.rows (lo := 0) (n := 249) (by decide) g1_504050502_0) (rings_cat (Hd1_504050502.rows (lo := 249) (n := 228) (by decide) g1_504050502_249) (rings_cat (Hd1_504050502.rows (lo := 477) (n := 233) (by decide) g1_504050502_477) (rings_cat (Hd1_504050502.rows (lo := 710) (n := 1079) (by decide) g1_504050502_710) (rings_cat (Hd1_504050502.rows (lo := 1789) (n := 1164) (by decide) g1_504050502_1789) (rings_cat (Hd1_504050502.rows (lo := 2953) (n := 1072) (by decide) g1_504050502_2953) (rings_cat (Hd1_504050502.rows (lo := 4025) (n := 1256) (by decide) g1_504050502_4025) (Hd1_504050502.rows (lo := 5281) (n := 479) (by decide) g1_504050502_5281))))))))
theorem d1_504050502 : Dead 769 451 (fun k => 1 ≤ k) p1_504050502 := dead_of (by decide) (closed_of Hd1_504050502 G1_504050502 (Hd1_504050502.split tr1_504050502 tf1_504050502 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_504050502_0) (fa_cat (List.all_eq_true.mp r1_504050502_1) (fa_cat (List.all_eq_true.mp r1_504050502_2) (fa_cat (List.all_eq_true.mp r1_504050502_3) (List.all_eq_true.mp r1_504050502_4))))))) _ (fun k h => h) hT1
end K8

import Cases.Tgt
import Cases.E1_504050100_0
import Cases.E1_504050100_1
import Cases.E1_504050100_2
import Cases.E1_504050100_3
import Cases.E1_504050100_4
import Cases.E1_504050100_5
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_504050100 : Head 769 451 1 true p1_504050100 PR1_504050100 3230 2373 1462 U1_504050100 682 50 2327500 14856 := head_ok invOK h1_504050100
theorem G1_504050100 : ∀ r < 5760, RingOK PR1_504050100 3230 2373 U1_504050100 r := rings_all (rings_cat (Hd1_504050100.rows (lo := 0) (n := 311) (by decide) g1_504050100_0) (rings_cat (Hd1_504050100.rows (lo := 311) (n := 312) (by decide) g1_504050100_311) (rings_cat (Hd1_504050100.rows (lo := 623) (n := 1158) (by decide) g1_504050100_623) (rings_cat (Hd1_504050100.rows (lo := 1781) (n := 1485) (by decide) g1_504050100_1781) (rings_cat (Hd1_504050100.rows (lo := 3266) (n := 1299) (by decide) g1_504050100_3266) (Hd1_504050100.rows (lo := 4565) (n := 1195) (by decide) g1_504050100_4565))))))
theorem d1_504050100 : Dead 769 451 (fun k => 1 ≤ k) p1_504050100 := dead_of (by decide) (closed_of Hd1_504050100 G1_504050100 (Hd1_504050100.split tr1_504050100 tf1_504050100 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_504050100_0) (fa_cat (List.all_eq_true.mp r1_504050100_1) (List.all_eq_true.mp r1_504050100_2))))) _ (fun k h => h) hT1
end K8

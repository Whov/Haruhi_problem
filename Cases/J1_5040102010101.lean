import Cases.Tgt
import Cases.E1_5040102010101_0
import Cases.E1_5040102010101_1
import Cases.E1_5040102010101_2
import Cases.E1_5040102010101_3
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_5040102010101 : Head 769 451 1 true p1_5040102010101 PR1_5040102010101 3300 2347 1381 U1_5040102010101 478 3689 2349000 17529 := head_ok invOK h1_5040102010101
theorem G1_5040102010101 : ∀ r < 5760, RingOK PR1_5040102010101 3300 2347 U1_5040102010101 r := rings_all (rings_cat (Hd1_5040102010101.rows (lo := 0) (n := 403) (by decide) g1_5040102010101_0) (rings_cat (Hd1_5040102010101.rows (lo := 403) (n := 841) (by decide) g1_5040102010101_403) (rings_cat (Hd1_5040102010101.rows (lo := 1244) (n := 1781) (by decide) g1_5040102010101_1244) (rings_cat (Hd1_5040102010101.rows (lo := 3025) (n := 2006) (by decide) g1_5040102010101_3025) (Hd1_5040102010101.rows (lo := 5031) (n := 729) (by decide) g1_5040102010101_5031)))))
theorem d1_5040102010101 : Dead 769 451 (fun k => 1 ≤ k) p1_5040102010101 := dead_of (by decide) (closed_of Hd1_5040102010101 G1_5040102010101 (Hd1_5040102010101.split tr1_5040102010101 tf1_5040102010101 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_5040102010101_0) (List.all_eq_true.mp r1_5040102010101_1)))) _ (fun k h => h) hT1
end K8

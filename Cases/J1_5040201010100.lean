import Cases.Tgt
import Cases.E1_5040201010100_0
import Cases.E1_5040201010100_1
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_5040201010100 : Head 769 451 1 true p1_5040201010100 PR1_5040201010100 3945 2935 1801 U1_5040201010100 27 2890 2725420 103937 := head_ok invOK h1_5040201010100
theorem G1_5040201010100 : ∀ r < 5760, RingOK PR1_5040201010100 3945 2935 U1_5040201010100 r := rings_all (rings_cat (Hd1_5040201010100.rows (lo := 0) (n := 3959) (by decide) g1_5040201010100_0) (Hd1_5040201010100.rows (lo := 3959) (n := 1801) (by decide) g1_5040201010100_3959))
theorem d1_5040201010100 : Dead 769 451 (fun k => 1 ≤ k) p1_5040201010100 := dead_of (by decide) (closed_of Hd1_5040201010100 G1_5040201010100 (Hd1_5040201010100.split tr1_5040201010100 tf1_5040201010100 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_5040201010100_0) (List.all_eq_true.mp r1_5040201010100_1)))) _ (fun k h => h) hT1
end K8
